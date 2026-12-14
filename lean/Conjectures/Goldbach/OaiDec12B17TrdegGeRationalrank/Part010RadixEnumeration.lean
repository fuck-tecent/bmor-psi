import Conjectures.Goldbach.OaiDec12B19Schanuel.Part006QuasiAdditivePi
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part039Decoding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.Radix
section

/-!
# The auxiliary prime-power radix

Associate binary width `b` to the power `L ^ Nat.log L (2 ^ b)`. The auxiliary module
consists of column vectors, and labels record two modular coordinates per index.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

variable (L b : ℕ)

/-- Auxiliary width (round **down**). Even zero allowed. -/
def depth : ℕ := Nat.log L (2 ^ b)

/-- Ring on auxiliary wires. -/
abbrev R := ZMod (L ^ depth L b)

abbrev Wire (I : Type) := I → R L b

/-- Wire subgroup. -/
abbrev Port (I : Type) := Submodule (R L b) (Wire L b I)

/-- Auxiliary labels, dual doubled (for complex use). -/
abbrev Label (I : Type) := I → R L b × R L b

lemma pow_depth_le : L ^ depth L b ≤ 2 ^ b :=
  Nat.pow_log_le_self L (by positivity)

lemma lt_pow_depth_mul [Fact L.Prime] : 2 ^ b < L ^ depth L b * L := by
  rw [← pow_succ]
  exact Nat.lt_pow_succ_log_self (Fact.out (p := L.Prime)).one_lt _

lemma depth_le [Fact L.Prime] : depth L b ≤ b := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  exact (Nat.pow_le_pow_left (Fact.out (p := L.Prime)).two_le _).trans (pow_depth_le L b)

lemma card_wire (I : Type) [Finite I] :
    Nat.card (Wire L b I) = (L ^ depth L b) ^ Nat.card I := by
  rw [Nat.card_fun, Nat.card_zmod]

lemma card_label (I : Type) [Finite I] :
    Nat.card (Label L b I) = Nat.card (Wire L b I) ^ 2 := by
  rw [Nat.card_fun, Nat.card_prod, mul_pow, sq, Nat.card_fun]

end OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

end
end

-- OAI.NumberTheory.ModularRescaling
section

/-!
# Rounded rescaling of finite cyclic groups

Map a residue to the floor of its representative times the ratio of the moduli.
Addition incurs a single carry, and round-trip rescaling with integer multiplication
has a bounded error.
-/

noncomputable section

namespace OAI.NumberTheory

section

variable {n : ℕ} (m : ℕ)

/-- Round on the way from source to target. -/
def rescaleZMod (x : ZMod n) : ZMod m :=
  ↑⌊(m : ℝ) / n * x.val⌋

@[simp] lemma rescaleZMod_zero : rescaleZMod m (0 : ZMod n) = 0 := by simp [rescaleZMod]

variable [NeZero n]

lemma rescaleZMod_intCast (a : ℤ) :
    rescaleZMod m (a : ZMod n) = ↑⌊(m : ℝ) / n * a⌋ := by
  let q := a / (n : ℤ)
  have e : ((a : ZMod n).val : ℝ) = a - (n : ℝ) * q := by
    exact_mod_cast (ZMod.val_intCast (n := n) a).trans
      (eq_sub_of_add_eq (Int.emod_add_mul_ediv a n))
  rw [rescaleZMod, e, mul_sub, ← mul_assoc, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]
  rw_mod_cast [Int.floor_sub_intCast]
  simp

lemma rescaleZMod_carry (x y : ZMod n) :
    ∃ d ∈ Finset.Icc (0 : ℤ) 1,
      (d : ZMod m) = rescaleZMod m (x + y) - (rescaleZMod m x + rescaleZMod m y) := by
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨y, rfl⟩ := ZMod.intCast_surjective y
  let a : ℝ := (m : ℝ) / n * x
  let b : ℝ := (m : ℝ) / n * y
  refine ⟨⌊a+b⌋ - (⌊a⌋+⌊b⌋), Finset.mem_Icc.mpr ?_, ?_⟩
  · have := Int.le_floor_add a b
    have := Int.le_floor_add_floor a b
    omega
  rw [← Int.cast_add, rescaleZMod_intCast, rescaleZMod_intCast, rescaleZMod_intCast]
  rw [Int.cast_add, mul_add, Int.cast_sub, Int.cast_add]

/-- A polynomial-sized scalar can spread rounding error, but it is
still confined to low digits. -/
lemma rescaleZMod_mul_error [NeZero m] (t : ℤ) (x : ZMod n) :
    ∃ d : ℤ, |(d : ℝ)| ≤ 1 + (n : ℝ) / m * |(t : ℝ)| ∧
      (d : ZMod n) = rescaleZMod n ((t : ZMod m) * rescaleZMod m x) - (t : ZMod n) * x := by
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
  rw [rescaleZMod_intCast, ← Int.cast_mul, rescaleZMod_intCast]
  let r : ℝ := (m : ℝ) / n * x
  let s : ℝ := (n : ℝ) / m * ((t : ℝ) * ⌊r⌋)
  rw [Int.cast_mul]
  refine ⟨⌊s⌋ - t*x, ?_, by rw [Int.cast_sub, Int.cast_mul]⟩
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have round (z : ℝ) : |(⌊z⌋ : ℝ) - z| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le z, Int.lt_floor_add_one z]
  rw [Int.cast_sub, Int.cast_mul]
  apply (abs_sub_le _ s _).trans
  refine add_le_add (round _) ?_
  have he : (t : ℝ) * x = (n : ℝ) / m * ((t : ℝ) * r) := by
    unfold r; field_simp
  rw [he]
  unfold s
  rw [← mul_sub, ← mul_sub, ← mul_assoc, abs_mul, abs_mul,
    abs_of_nonneg (div_nonneg hn.le hm.le)]
  exact mul_le_of_le_one_right (by positivity) (round _)

end

end OAI.NumberTheory

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.ApproximateMatrixAction
section

/-!
# Approximate actions of modular matrices

Transfer the action of a matrix over the auxiliary radix to binary labels by rounded
rescaling. The action reverses the direction of the matrix and is additive and
functorial modulo errors of negligible normalized logarithmic size.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

open OAI.NumberTheory (rescaleZMod rescaleZMod_carry rescaleZMod_mul_error)

open OAI.NumberTheory.Transcendence.Schanuel
open OAI.Analysis Matrix Filter Topology

variable {ι : Type}

/-- Macroscopic regime. Weight tends to zero, scaled bit-width has a
real limit. -/
structure CompatibleRadixScale (s : Scale ι) (b : ι → ℕ) : Prop where
  null : Tendsto s.weight s.U (𝓝 0)
  lim : ∃ t : ℝ, Tendsto (fun i ↦ s.weight i * b i) s.U (𝓝 t)

section

variable {s : Scale ι}

lemma eval_const (h : Tendsto s.weight s.U (𝓝 0)) (c : ℝ) :
    s.eval (fun _ ↦ c) = 0 :=
  (s.eval_eq_zero_iff).mpr (by simpa using h.mul_const c)

lemma thin_of_codes (h : Tendsto s.weight s.U (𝓝 0)) {X Y : ι → Type} {A : Type}
    {f : ∀ i, X i → Y i} (c : Finset A) (decode : ∀ i, A → Y i)
    (H : ∀ i x, ∃ a ∈ c, decode i a = f i x) :
    s.Thin f := by
  apply Scale.Thin.of_encard_bound (fun _ ↦ c.card) (eval_const h _).le
  refine .of_forall fun i ↦ ?_
  have hsub : Set.range (f i) ⊆ decode i '' (c : Set A) := by
    rintro _ ⟨x, rfl⟩; exact H i x
  simpa using (Set.encard_le_encard hsub).trans (Set.encard_image_le _ _)

end

section

variable {s : Scale ι} (h : Tendsto s.weight s.U (𝓝 0))
  (n m : ι → ℕ) [∀ i, NeZero (n i)]

include h

lemma quasi_rescaleZMod :
    s.QuasiAdditive (fun i (x : ZMod (n i)) ↦ rescaleZMod (m i) x) := by
  apply thin_of_codes h (Finset.Icc (0 : ℤ) 1) (fun _ ↦ Int.cast)
  exact fun _ _ ↦ rescaleZMod_carry ..

lemma near_rescaleZMod_rescaleZMod [∀ i, NeZero (m i)]
    (A : ℕ) (hA : ∀ i, n i ≤ A * m i) :
    s.Near (fun i (x : ZMod (n i)) ↦ rescaleZMod (n i) (rescaleZMod (m i) x))
      (fun _ x ↦ x) := by
  apply thin_of_codes h (Finset.Icc (-(1 + (A : ℤ))) (1 + A)) (fun _ ↦ Int.cast)
  intro i x
  obtain ⟨d, hd, e⟩ := rescaleZMod_mul_error (m i) 1 x
  refine ⟨d, Finset.mem_Icc.mpr (abs_le.mp ?_), by simpa using e⟩
  have hm := Nat.pos_of_ne_zero (NeZero.ne (m i))
  have : (n i : ℝ) / m i ≤ A := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hA i
  simp only [Int.cast_one, abs_one, mul_one] at hd
  exact_mod_cast hd.trans (by gcongr : _ ≤ 1 + (A : ℝ))

end

/-! ## Physical versus auxiliary -/

variable {L : ℕ} {I J H : Type}

section

variable {b : ℕ}

/-- Binary → auxiliary. -/
def toPrimePowerLabels (L : ℕ) (x : ComplexDigits b I) : Label L b I :=
  fun i ↦ (rescaleZMod _ (x i).1, rescaleZMod _ (x i).2)

/-- Auxiliary → binary. -/
def toBinaryLabels (x : Label L b I) : ComplexDigits b I :=
  fun i ↦ (rescaleZMod _ (x i).1, rescaleZMod _ (x i).2)

@[simp] lemma toPrimePowerLabels_zero : toPrimePowerLabels L (0 : ComplexDigits b I) = 0 := by
  ext <;> simp [toPrimePowerLabels]

@[simp] lemma toBinaryLabels_zero : toBinaryLabels (0 : Label L b I) = 0 := by
  ext <;> simp [toBinaryLabels]

variable [Fintype J]

/-- Label pullback along a wire matrix. -/
def labelMap (M : Matrix J I (R L b)) : Label L b J →+ Label L b I where
  toFun x i := ((Mᵀ *ᵥ (fun j ↦ (x j).1)) i, (Mᵀ *ᵥ (fun j ↦ (x j).2)) i)
  map_zero' := by ext <;> exact congrFun (mulVec_zero _) _
  map_add' _ _ := by ext <;> exact congrFun (mulVec_add _ _ _) _

lemma labelMap_fst (M : Matrix J I (R L b)) (x : Label L b J) (i : I) :
    (labelMap M x i).1 = (Mᵀ *ᵥ (fun j ↦ (x j).1)) i := rfl

lemma labelMap_snd (M : Matrix J I (R L b)) (x : Label L b J) (i : I) :
    (labelMap M x i).2 = (Mᵀ *ᵥ (fun j ↦ (x j).2)) i := rfl

lemma labelMap_apply (M : Matrix J I (R L b)) (x : Label L b J) (i : I) :
    labelMap M x i = ∑ j, M j i • x j := by
  ext
  · rw [Prod.fst_sum]; rfl
  · rw [Prod.snd_sum]; rfl

lemma labelMap_mul [Fintype H] (M : Matrix H J (R L b)) (N : Matrix J I (R L b))
    (x : Label L b H) :
    labelMap (M * N) x = labelMap N (labelMap M x) := by
  ext <;> simp [labelMap_fst, labelMap_snd, transpose_mul, mulVec_mulVec]

lemma labelMap_add (M N : Matrix J I (R L b)) (x : Label L b J) :
    labelMap (M + N) x = labelMap M x + labelMap N x := by
  ext <;> simp [labelMap_fst, labelMap_snd, add_mulVec]

lemma labelMap_neg (M : Matrix J I (R L b)) (x : Label L b J) :
    labelMap (-M) x = -(labelMap M x) := by
  ext <;> simp [labelMap_fst, labelMap_snd, neg_mulVec]

lemma labelMap_zero (x : Label L b J) :
    labelMap (0 : Matrix J I _) x = 0 := by
  ext <;> simp [labelMap_fst, labelMap_snd]

lemma labelMap_one [DecidableEq J] (x : Label L b J) :
    labelMap (1 : Matrix J J _) x = x := by
  ext <;> simp [labelMap_fst, labelMap_snd]

/-- Virtual label map on physical buses, contravariant in the wire
matrix. -/
def approximateAction (M : Matrix J I (R L b)) (x : ComplexDigits b J) : ComplexDigits b I :=
  toBinaryLabels (labelMap M (toPrimePowerLabels L x))

lemma approximateAction_apply (M : Matrix J I (R L b)) (x : ComplexDigits b J) :
    approximateAction M x = toBinaryLabels (labelMap M (toPrimePowerLabels L x)) := rfl

@[simp] lemma approximateAction_zero (x : ComplexDigits b J) : approximateAction (0 : Matrix J I (R L b)) x = 0 := by
  rw [approximateAction_apply, labelMap_zero, toBinaryLabels_zero]

@[simp] lemma approximateAction_apply_zero (M : Matrix J I (R L b)) : approximateAction M 0 = 0 := by
  rw [approximateAction_apply, toPrimePowerLabels_zero, map_zero, toBinaryLabels_zero]

end

/-! ## Macroscopic behavior -/

variable {s : Scale ι} {b : ι → ℕ}

lemma quasi_labelMap [Fintype J] (M : ∀ i, Matrix J I (R L (b i))) :
    s.QuasiAdditive (fun i x ↦ labelMap (M i) x) :=
  .of_additive fun _ _ _ ↦ map_add ..

section

variable (I : Type) [Finite I] {X Y : ι → Type} [∀ i, AddCommGroup (Y i)]
  {f g : ∀ i, X i → Y i}

lemma near_double (h : s.Near f g) :
    s.Near
      (fun i (x : I → X i × X i) j ↦ (f i (x j).1, f i (x j).2))
      (fun i x j ↦ (g i (x j).1, g i (x j).2)) :=
  Scale.Near.pi fun j ↦
    (h.comp_right (fun i (x : I → X i × X i) ↦ (x j).1)).pair
      (h.comp_right (fun i (x : I → X i × X i) ↦ (x j).2))

lemma quasi_double [∀ i, AddCommGroup (X i)] (h : s.QuasiAdditive f) :
    s.QuasiAdditive (fun i (x : I → X i × X i) j ↦ (f i (x j).1, f i (x j).2)) :=
  Scale.QuasiAdditive.pi fun j ↦
    have h₁ : s.QuasiAdditive (fun i (x : I → X i × X i) ↦ (x j).1) :=
      .of_additive fun _ _ _ ↦ rfl
    have h₂ : s.QuasiAdditive (fun i (x : I → X i × X i) ↦ (x j).2) :=
      .of_additive fun _ _ _ ↦ rfl
    (h.comp h₁).pair (h.comp h₂)

end

namespace CompatibleRadixScale

variable (w : CompatibleRadixScale s b)
include w

section

variable (L I) [Finite I]

lemma quasi_toPrimePowerLabels :
    s.QuasiAdditive (fun i (x : ComplexDigits (b i) I) ↦ toPrimePowerLabels L x) := by
  exact quasi_double I (quasi_rescaleZMod w.null (fun i ↦ 2 ^ b i) (fun i ↦ L ^ depth L (b i)))

variable [Fact L.Prime]

lemma quasi_toBinaryLabels :
    s.QuasiAdditive (fun i (x : Label L (b i) I) ↦ toBinaryLabels x) :=
  quasi_double I (quasi_rescaleZMod w.null (fun i ↦ L ^ depth L (b i)) (fun i ↦ 2 ^ b i))

lemma near_toBinaryLabels_toPrimePowerLabels :
    s.Near (fun i (x : ComplexDigits (b i) I) ↦ toBinaryLabels (toPrimePowerLabels L x)) (fun _ x ↦ x) :=
  near_double I (near_rescaleZMod_rescaleZMod w.null (fun i ↦ 2 ^ b i) (fun i ↦ L ^ depth L (b i))
    L (fun _ ↦ (lt_pow_depth_mul L _).le.trans (mul_comm _ _).le))

lemma near_toPrimePowerLabels_toBinaryLabels :
    s.Near (fun i (x : Label L (b i) I) ↦ toPrimePowerLabels L (toBinaryLabels x)) (fun _ x ↦ x) :=
  near_double I (near_rescaleZMod_rescaleZMod w.null (fun i ↦ L ^ depth L (b i)) (fun i ↦ 2 ^ b i)
    1 (fun _ ↦ (pow_depth_le _ _).trans (one_mul _).ge))

end

variable [Fact L.Prime] [Fintype J]

lemma quasi_approximateAction [Finite I] (M : ∀ i, Matrix J I (R L (b i))) :
    s.QuasiAdditive (fun i ↦ approximateAction (M i)) :=
  (w.quasi_toBinaryLabels L I).comp ((quasi_labelMap M).comp (w.quasi_toPrimePowerLabels L J))

variable (L J) in
lemma approximateAction_one [DecidableEq J] :
    s.Near (fun i ↦ approximateAction (1 : Matrix J J (R L (b i)))) (fun _ x ↦ x) := by
  unfold approximateAction
  simp only [labelMap_one]
  exact w.near_toBinaryLabels_toPrimePowerLabels L J

variable [Finite I]

lemma approximateAction_mul [Fintype H]
    (M : ∀ i, Matrix H J (R L (b i))) (N : ∀ i, Matrix J I (R L (b i))) :
    s.Near (fun i ↦ approximateAction (M i * N i)) (fun i x ↦ approximateAction (N i) (approximateAction (M i) x)) := by
  unfold approximateAction
  simp only [labelMap_mul]
  exact (w.quasi_toBinaryLabels L I).map_near ((quasi_labelMap N).map_near
    ((w.near_toPrimePowerLabels_toBinaryLabels L J).symm.comp_right (fun i x ↦ labelMap (M i) (toPrimePowerLabels L x))))

lemma approximateAction_add (M N : ∀ i, Matrix J I (R L (b i))) :
    s.Near (fun i ↦ approximateAction (M i + N i)) (fun i x ↦ approximateAction (M i) x + approximateAction (N i) x) := by
  unfold approximateAction
  simp only [labelMap_add]
  exact (w.quasi_toBinaryLabels L I).map_add
    (fun i x ↦ labelMap (M i) (toPrimePowerLabels L x)) (fun i x ↦ labelMap (N i) (toPrimePowerLabels L x))

lemma approximateAction_neg (M : ∀ i, Matrix J I (R L (b i))) :
    s.Near (fun i ↦ approximateAction (-M i)) (fun i x ↦ -approximateAction (M i) x) := by
  unfold approximateAction
  simp only [labelMap_neg]
  exact (w.quasi_toBinaryLabels L I).map_neg (fun i x ↦ labelMap (M i) (toPrimePowerLabels L x))

end CompatibleRadixScale

end OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

end
end

-- OAI.NumberTheory.ModulusFactorization
section

/-!
# Coordinates for a factored cyclic group

For a modulus `a * b`, combine reduction modulo `a` with the quotient of the natural
representative by `a`. These two coordinates recover the original residue.
-/

noncomputable section
namespace OAI.NumberTheory

structure ModulusFactorization (n : ℕ) where
  a : ℕ
  b : ℕ
  eq : a * b = n

namespace ModulusFactorization

variable {n : ℕ} (f : ModulusFactorization n)

lemma dvd : f.a ∣ n := ⟨f.b, f.eq.symm⟩

/-- Reduction modulo the first factor. -/
def residue : ZMod n →+* ZMod f.a :=
  ZMod.castHom f.dvd _

lemma surjective_residue : Function.Surjective f.residue := by
  intro x
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  exact ⟨z, map_intCast _ _⟩

variable [NeZero n]

instance : NeZero f.a := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne _) f.dvd⟩

instance : NeZero f.b :=
  ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) ⟨f.a, (mul_comm ..).trans f.eq |>.symm⟩⟩

lemma high_intCast (z : ℤ) :
    rescaleZMod f.b (z : ZMod n) = ↑(z / f.a) := by
  have : (n : ℝ) = f.b * (f.a : ℝ) := by exact_mod_cast ((mul_comm ..).trans f.eq).symm
  rw [rescaleZMod_intCast, this, ← div_div, div_self (Nat.cast_ne_zero.mpr (NeZero.ne _)), one_div,
    ← div_eq_inv_mul, Int.floor_div_natCast, Int.floor_intCast]

def combine (h : ZMod f.b) (l : ZMod f.a) : ZMod n :=
  ↑((f.a : ℤ) * h.val + l.val)

lemma residue_combine (h : ZMod f.b) (l : ZMod f.a) : f.residue (f.combine h l) = l := by
  simp [combine]

lemma high_combine (h : ZMod f.b) (l : ZMod f.a) :
    rescaleZMod f.b (f.combine h l) = h := by
  have ha : (f.a : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne f.a
  rw [combine, f.high_intCast, add_comm, Int.add_mul_ediv_left _ _ ha, ← Int.natCast_ediv,
    Nat.div_eq_of_lt (ZMod.val_lt l)]
  simp

lemma up_intCast (z : ℤ) :
    rescaleZMod n (z : ZMod f.a) = f.b * (z : ZMod n) := by
  have : (n : ℝ) / f.a = ((f.b : ℤ) : ℝ) := by
    rw [div_eq_iff (Nat.cast_ne_zero.mpr (NeZero.ne _))]
    exact_mod_cast ((mul_comm ..).trans f.eq).symm
  rw [rescaleZMod_intCast, this, ← Int.cast_mul, Int.floor_intCast, Int.cast_mul, Int.cast_natCast]

lemma up_residue (x : ZMod n) : rescaleZMod n (f.residue x) = f.b * x := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast, f.up_intCast]

lemma down_up (x : ZMod f.a) : rescaleZMod f.a (rescaleZMod n x) = x := by
  let g : ModulusFactorization n := ⟨f.b, f.a, (mul_comm ..).trans f.eq⟩
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  have h : rescaleZMod n (z : ZMod f.a) = (↑((g.a : ℤ) * z) : ZMod n) := by
    rw [f.up_intCast, Int.cast_mul, Int.cast_natCast]
  rw [h, g.high_intCast, Int.mul_ediv_cancel_left]
  exact_mod_cast NeZero.ne g.a

lemma injective_up : Function.Injective (rescaleZMod n : ZMod f.a → ZMod n) :=
  (Function.LeftInverse.injective f.down_up)

end ModulusFactorization
end OAI.NumberTheory

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.MatrixPermutations
section

/-!
# Permutations realizing modular matrix actions

State an exact action of the modular general linear group by permutations of binary
labels. It agrees asymptotically with the inverse matrix action, and the coordinate
functions satisfy exact equivariance and summation laws.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

open OAI.NumberTheory.Transcendence.Schanuel
open OAI.Analysis Matrix Equiv

section

abbrev Lamp (b : ℕ) (I : Type) := Bits (b * (2 * Nat.card I))

lemma card_lamp (b : ℕ) (I : Type) [Finite I] :
    Nat.card (Lamp b I) = Nat.card (ComplexDigits b I) := by
  rw [Nat.card_zmod, Nat.card_fun, Nat.card_prod, Nat.card_zmod, pow_mul, pow_mul, sq]

variable (L : ℕ) (I : Type) [Fintype I] [DecidableEq I]

structure MatrixPermutationModel (b : ℕ) where
  fly : GL I (R L b) →* Perm (ComplexDigits b I)
  lamp : ComplexDigits b I ≃ Lamp b I
  pay : I → Wire L b I → ComplexDigits b I → Lamp b I

instance (b : ℕ) : Nonempty (MatrixPermutationModel L I b) := by
  obtain ⟨e⟩ := Finite.card_eq.mp (card_lamp b I).symm
  exact ⟨⟨1, e, 0⟩⟩

variable {L I}

/-- Exact requirements. -/
structure MatrixPermutationModel.Correct {b : ℕ} (d : MatrixPermutationModel L I b) : Prop where
  twist (j : I) (v : Wire L b I) (g : GL I (R L b)) (x : ComplexDigits b I) :
    d.pay j v (d.fly g x) = d.pay j (g⁻¹.val *ᵥ v) x
  total (x : ComplexDigits b I) :
    ∑ j, d.pay j (Pi.single j 1) x = d.lamp x

/-- Requirements on the family of devices for one L and slot type. -/
structure MatrixPermutationModel.Good (d : ∀ b, MatrixPermutationModel L I b) : Prop where
  correct (b) : (d b).Correct
  near {ι : Type} {s : Scale ι} {b : ι → ℕ} (w : CompatibleRadixScale s b)
    (g : ∀ i, GL I (R L (b i))) :
    s.Near (fun i x ↦ (d (b i)).fly (g i) x)
      (fun i ↦ approximateAction (g i)⁻¹.val)
  quasi {ι : Type} {s : Scale ι} {b : ι → ℕ} (w : CompatibleRadixScale s b) :
    s.QuasiAdditive (fun i x ↦ (d (b i)).lamp x)
  delivered {ι : Type} {s : Scale ι} {b : ι → ℕ} (w : CompatibleRadixScale s b)
    (j : I) (v : ∀ i, Wire L (b i) I) :
    s.Near
      (fun i x ↦ (d (b i)).lamp.symm ((d (b i)).pay j (v i) x))
      (fun i ↦ approximateAction (vecMulVec (v i) (Pi.single j 1)))

/-- Assembly node: there exist good devices. -/
class HasMatrixPermutationModels : Prop where
  solution (L : ℕ) [Fact L.Prime] (I : Type) [Fintype I] [DecidableEq I] :
    ∃ d : ∀ b, MatrixPermutationModel L I b, MatrixPermutationModel.Good d

end

variable {L : ℕ} {I : Type} [Fintype I] [DecidableEq I] {b : ℕ}

open Classical in
private def devices (L : ℕ) (I : Type) [Fintype I] [DecidableEq I] :
    ∀ b, MatrixPermutationModel L I b :=
  if h : ∃ d : ∀ b, MatrixPermutationModel L I b, MatrixPermutationModel.Good d then h.choose else Classical.ofNonempty

/-- The exact representation on the physical bus. -/
def fly : GL I (R L b) →* Perm (ComplexDigits b I) :=
  (devices L I b).fly

/-- Macroscopically quasi-additive. -/
def lampNumber (L : ℕ) : ComplexDigits b I ≃ Lamp b I :=
  (devices L I b).lamp

/-- Cycle payment from the input bus, for outsideMap recipient slot. -/
def pay : I → Wire L b I → ComplexDigits b I → Lamp b I :=
  (devices L I b).pay

variable [Fact L.Prime] [HasMatrixPermutationModels]

private theorem good : MatrixPermutationModel.Good (devices L I) := by
  rw [devices, dite_eq_left (HasMatrixPermutationModels.solution L I)]
  exact (HasMatrixPermutationModels.solution L I).choose_spec

theorem pay_fly (j : I) (v : Wire L b I) (g : GL I (R L b)) (x : ComplexDigits b I) :
    pay j v (fly g x) = pay j (g⁻¹.val *ᵥ v) x :=
  (good.correct b).twist ..

theorem total_pay (x : ComplexDigits b I) :
    ∑ j, pay (L := L) j (Pi.single j 1) x = lampNumber L x :=
  (good.correct b).total ..

theorem total_pay_col (g : GL I (R L b)) (x : ComplexDigits b I) :
    ∑ j, pay j (g.val.col j) x = lampNumber L (fly (g⁻¹) x) := by
  rw [← total_pay]
  simp_rw [pay_fly, inv_inv, mulVec_single_one]

namespace CompatibleRadixScale

variable {ι : Type} {s : Scale ι} {a : ι → ℕ} (w : CompatibleRadixScale s a)
include w

theorem near_fly (g : ∀ i, GL I (R L (a i))) :
    s.Near (fun i x ↦ fly (g i) x) (fun i ↦ approximateAction (g i)⁻¹.val) :=
  good.near w g

theorem near_fly_symm (g : ∀ i, GL I (R L (a i))) :
    s.Near (fun i x ↦ (fly (g i)).symm x) (fun i ↦ approximateAction (g i).val) := by
  simpa only [map_inv, inv_inv, Perm.inv_def] using w.near_fly (fun i ↦ (g i)⁻¹)

theorem quasi_fly (g : ∀ i, GL I (R L (a i))) :
    s.QuasiAdditive (fun i x ↦ fly (g i) x) :=
  (w.near_fly g).symm.quasi (w.quasi_approximateAction _)

variable (L I) in
theorem quasi_lampNumber :
    s.QuasiAdditive (fun i (x : ComplexDigits (a i) I) ↦ lampNumber L x) :=
  good.quasi w

theorem near_pay (j : I) (v : ∀ i, Wire L (a i) I) :
    s.Near
      (fun i x ↦ (lampNumber L).symm (pay j (v i) x))
      (fun i ↦ approximateAction (vecMulVec (v i) (Pi.single j 1))) :=
  good.delivered w j v

variable (L I) in
/-- Reflection of the outsideMap lamp. -/
theorem near_lamp_neg :
    s.Near
      (fun i (y : ComplexDigits (a i) I) ↦ (lampNumber L).symm (-(lampNumber L y)))
      (fun _ y ↦ -y) :=
  ((w.quasi_lampNumber L I).symm.map_neg
    (fun i (y : ComplexDigits (a i) I) ↦ lampNumber L y)).congr_right
      (fun _ _ ↦ by rw [symm_apply_apply])

/-- Cable subtraction. -/
theorem near_lamp_sub_pay (j : I) (v : ∀ i, Wire L (a i) I) :
    s.Near
      (fun i (p : ComplexDigits (a i) I × ComplexDigits (a i) I) ↦
        (lampNumber L).symm (lampNumber L p.1 - pay j (v i) p.2))
      (fun i p ↦ p.1 - approximateAction (vecMulVec (v i) (Pi.single j 1)) p.2) := by
  refine ((w.quasi_lampNumber L I).symm.map_sub
    (fun i (p : ComplexDigits (a i) I × ComplexDigits (a i) I) ↦ lampNumber L p.1)
    (fun i p ↦ pay j (v i) p.2)).trans ?_
  exact Scale.Near.sub (.of_forall fun _ _ ↦ symm_apply_apply ..)
    ((w.near_pay j v).comp_right fun _ ↦ Prod.snd)

end CompatibleRadixScale

end OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

end
end

-- OAI.NumberTheory.RadixEnumeration
section

/-!
# Radix enumeration with subgroup blocks

Enumerate modular tuples by additive coordinate contributions whose carries take few
values. The same enumeration identifies initial intervals with scalar annihilator
subgroups.
-/

noncomputable section
namespace OAI.NumberTheory

structure RadixEnumeration (n : ℕ) (D : Type) [Fintype D] where
  fee : D → ZMod n → ℕ
  zero_fee (d) : fee d 0 = 0
  price : (D → ZMod n) → ℕ
  price_eq (x) : price x = ∑ d, fee d (x d)
  bij : Set.BijOn price Set.univ (Set.Iio (n ^ Fintype.card D))

namespace RadixEnumeration

variable {n : ℕ} {D : Type} [Fintype D] (t : RadixEnumeration n D)

def Block (s : ℕ) : Prop :=
  s ≤ n ^ Fintype.card D ∧ ∃ r : ℕ, ∀ x, t.price x < s ↔ r • x = 0

lemma injective : Function.Injective t.price := Set.injOn_univ.mp t.bij.injOn

lemma lt (x) : t.price x < n ^ Fintype.card D := t.bij.mapsTo (Set.mem_univ x)

lemma price_zero : t.price 0 = 0 := by rw [t.price_eq]; simp [t.zero_fee]

lemma block_one : t.Block 1 :=
  ⟨(Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt (t.lt 0))),
    1, fun x ↦ by rw [one_smul, Nat.lt_one_iff, ← t.injective.eq_iff (a := x), t.price_zero]⟩

/-- Carry complexity. -/
def Light (M : ℕ) : Prop :=
  ∃ c : Finset ℤ, c.card ≤ M ∧
    ∀ x y, (t.price (x+y) : ℤ) - (t.price x + (t.price y : ℤ)) ∈ c

/-- Tiling overhead. -/
def Tiles (A : ℕ) : Prop :=
  ∀ N : ℕ, ∃ p ≤ N / (n ^ Fintype.card D) + A,
    ∃ s : Fin p → ℕ, ∑ j, s j = N ∧ ∀ j, t.Block (s j)

section TensorBound

variable [NeZero n] (f : ModulusFactorization n)

/-! Peel a high digit. -/

private def digit (x : ZMod n) : Fin f.b :=
  ⟨(rescaleZMod f.b x).val, ZMod.val_lt _⟩

private def weave (x : D → ZMod n) : Fin (f.b ^ Fintype.card D) :=
  finFunctionFinEquiv (fun j ↦ digit f (x ((Fintype.equivFin D).symm j)))

private def weight (j : D) : ℕ :=
  f.b ^ (Fintype.equivFin D j).val

private lemma weave_eq (x : D → ZMod n) :
    (weave f x).val = ∑ j, (digit f (x j)).val * weight f j := by
  rw [weave, finFunctionFinEquiv_apply, ← Equiv.sum_comp (Fintype.equivFin D)]
  simp only [Equiv.symm_apply_apply, weight]

private def rest (x : D → ZMod n) : D → ZMod f.a :=
  fun j ↦ f.residue (x j)

private lemma onto (d : Fin (f.b ^ Fintype.card D)) (y : D → ZMod f.a) :
    ∃ x, weave f x = d ∧ rest f x = y := by
  obtain ⟨z, rfl⟩ := finFunctionFinEquiv.surjective d
  refine ⟨fun j ↦ f.combine (z (Fintype.equivFin D j)).val (y j), ?_,
    funext fun j ↦ f.residue_combine ..⟩
  rw [weave]
  congr 1
  funext i
  rw [Equiv.apply_symm_apply]
  ext
  simp [digit, ModulusFactorization.high_combine, ZMod.val_natCast, Nat.mod_eq_of_lt]

private def carries : Finset ℤ := {0, 1, -(f.b : ℤ), 1 - (f.b : ℤ)}

private lemma digit_carry (x y : ZMod n) :
    ((digit f (x+y)).val : ℤ) - ((digit f x).val + ((digit f y).val : ℤ)) ∈ carries f := by
  obtain ⟨c, hc, h⟩ := rescaleZMod_carry f.b x y
  rw [Finset.mem_Icc] at hc
  let e := ((digit f (x+y)).val : ℤ) - ((digit f x).val + ((digit f y).val : ℤ))
  have dvd : (f.b : ℤ) ∣ e - c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [e, digit, h]
  obtain ⟨r, hr⟩ := dvd
  have ge : -2 < r := by
    by_contra! h'
    have := mul_le_mul_of_nonneg_left h' (Int.natCast_nonneg f.b)
    unfold e at hr
    omega
  have le : r < 1 := by
    by_contra! h'
    have := mul_le_mul_of_nonneg_left h' (Int.natCast_nonneg f.b)
    unfold e at hr
    omega
  change e ∈ carries f
  simp only [carries, Finset.mem_insert, Finset.mem_singleton]
  interval_cases r <;> omega

variable (u : RadixEnumeration f.a D)

private abbrev q (D : Type) [Fintype D] := f.b ^ Fintype.card D

private def join (x : D → ZMod n) : ℕ :=
  (weave f x).val + q f D * u.price (rest f x)

private lemma join_lt (x : D → ZMod n) (s : ℕ) :
    join f u x < q f D * s ↔ u.price (rest f x) < s := by
  rw [join, mul_comm _ s, ← Nat.div_lt_iff_lt_mul (NeZero.pos (q f D)),
    Nat.add_mul_div_left _ _ (NeZero.pos _), Nat.div_eq_of_lt (weave f x).isLt, zero_add]

omit [NeZero n] in
private lemma total (D : Type) [Fintype D] :
    q f D * f.a ^ Fintype.card D = n ^ Fintype.card D := by
  rw [q, ← mul_pow, mul_comm, f.eq]

private lemma bij_join :
    Set.BijOn (join f u) Set.univ (Set.Iio (n ^ Fintype.card D)) := by
  have lt (x) : join f u x < n ^ Fintype.card D :=
    (total f D) ▸ ((join_lt f u x _).mpr (u.lt _))
  have sur : Set.SurjOn (join f u) Set.univ (Set.Iio (n ^ Fintype.card D)) := by
    intro i hi
    have h : i / q f D < f.a ^ Fintype.card D := by
      rw [Nat.div_lt_iff_lt_mul (NeZero.pos _), mul_comm, total]
      exact hi
    obtain ⟨y, -, hy⟩ := u.bij.surjOn h
    obtain ⟨x, hx, rfl⟩ := onto f ⟨i % q f D, Nat.mod_lt _ (NeZero.pos _)⟩ y
    exact ⟨x, Set.mem_univ _, by rw [join, hx, hy]; exact Nat.mod_add_div ..⟩
  let g (x) : Fin (n ^ Fintype.card D) := ⟨_, lt x⟩
  have bg : Function.Bijective g := by
    classical
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨fun i ↦ ?_, by simp [ZMod.card]⟩
    obtain ⟨x, -, hx⟩ := sur i.isLt
    exact ⟨x, Fin.ext hx⟩
  exact ⟨fun x _ ↦ lt x, fun _ _ _ _ h ↦ bg.1 (Fin.ext h), sur⟩

private def extend : RadixEnumeration n D where
  price := join f u
  bij := bij_join f u
  fee j x := (digit f x).val * weight f j + q f D * u.fee j (f.residue x)
  zero_fee j := by simp [digit, u.zero_fee]
  price_eq x := by
    rw [join, weave_eq, u.price_eq, Finset.mul_sum, Finset.sum_add_distrib]
    rfl

private lemma light {M} (h : u.Light M) : (extend f u).Light (4 ^ Fintype.card D * M) := by
  classical
  obtain ⟨c, hc, hh⟩ := h
  let p := Fintype.piFinset (fun _ : D ↦ carries f)
  have h4 : (carries f).card ≤ 4 := by
    unfold carries
    refine (Finset.card_insert_le ..).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le ..).trans (Nat.succ_le_succ ?_)
    exact Finset.card_le_two
  have hp : p.card ≤ 4 ^ Fintype.card D := by
    simpa [p] using Nat.pow_le_pow_left h4 (Fintype.card D)
  let val (v : D → ℤ) : ℤ := ∑ j, v j * weight f j
  refine ⟨(p ×ˢ c).image (fun z ↦ val z.1 + q f D * z.2), ?_, ?_⟩
  · apply Finset.card_image_le.trans
    rw [Finset.card_product]
    exact Nat.mul_le_mul hp hc
  intro x y
  let v (j : D) : ℤ :=
    ((digit f ((x+y) j)).val : ℤ) - ((digit f (x j)).val + ((digit f (y j)).val : ℤ))
  have hv : v ∈ p := Fintype.mem_piFinset.mpr (fun j ↦ digit_carry ..)
  have vv : val v = ((weave f (x+y)).val : ℤ) -
      ((weave f x).val + ((weave f y).val : ℤ)) := by
    simp only [val, v, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      weave_eq, Nat.cast_sum, Nat.cast_mul]
  refine Finset.mem_image.mpr ⟨(v, _), Finset.mem_product.mpr
    ⟨hv, hh (rest f x) (rest f y)⟩, ?_⟩
  have r : rest f (x+y) = rest f x + rest f y := funext fun _ ↦ map_add ..
  simp only [vv, extend, join, r, Nat.cast_add, Nat.cast_mul]
  ring

private lemma block {s} (h : u.Block s) : (extend f u).Block (q f D * s) := by
  obtain ⟨hs, r, hr⟩ := h
  refine ⟨(Nat.mul_le_mul_left _ hs).trans (total f D).le, f.b * r, fun x ↦ ?_⟩
  have rr : r • rest f x = rest f (r • x) := funext fun _ ↦ (map_nsmul ..).symm
  rw [show (extend f u).price x = join f u x from rfl, join_lt, hr, rr, mul_smul]
  generalize (r • x) = y
  rw [funext_iff, funext_iff]
  refine forall_congr' fun j ↦ ?_
  change f.residue (y j) = 0 ↔ f.b • y j = 0
  rw [← f.injective_up.eq_iff, rescaleZMod_zero, f.up_residue, nsmul_eq_mul]

private lemma tiles {A B} (h : u.Tiles A) (le : A + q f D ≤ B) : (extend f u).Tiles B := by
  intro N
  obtain ⟨p, hp, s, sum, hs⟩ := h (N / q f D)
  refine ⟨p + N % q f D, ?_, Fin.append (fun j ↦ q f D * s j) (fun _ ↦ 1), ?_, ?_⟩
  · rw [Nat.div_div_eq_div_mul, total] at hp
    have := Nat.mod_lt N (NeZero.pos (q f D))
    omega
  · rw [Fin.sum_univ_add]
    simp [← Finset.mul_sum, sum, Nat.div_add_mod]
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j; simpa using block f u (hs j)
    · intro j; simpa using (extend f u).block_one

end TensorBound

variable (D)

private theorem root : ∃ t : RadixEnumeration 1 D, t.Light 1 ∧ t.Tiles 0 := by
  let t : RadixEnumeration 1 D :=
    { fee := 0
      zero_fee := fun _ ↦ rfl
      price := 0
      price_eq := fun _ ↦ by simp
      bij := by
        refine ⟨fun _ _ ↦ by simp, fun _ _ _ _ _ ↦ Subsingleton.elim .., ?_⟩
        intro j hj
        have : j = 0 := by simpa using hj
        subst j
        exact ⟨0, Set.mem_univ _, rfl⟩ }
  exact ⟨t, ⟨{0}, by simp, fun _ _ ↦ by simp [t]⟩,
    fun N ↦ ⟨N, by simp, fun _ ↦ 1, by simp, fun _ ↦ t.block_one⟩⟩

/-- With k chunks, each at most h places. -/
theorem plan (L h k r : ℕ) [NeZero L] (le : r ≤ k*h) :
    ∃ t : RadixEnumeration (L ^ r) D,
      t.Light ((4 ^ Fintype.card D) ^ k) ∧ t.Tiles (k * (L ^ Fintype.card D) ^ h) := by
  induction k generalizing r with
  | zero =>
    have : r = 0 := by simpa using le
    rw [this, pow_zero, pow_zero, zero_mul]
    exact root D
  | succ k ih =>
    let f : ModulusFactorization (L ^ r) :=
      ⟨L ^ (r-h), L ^ min r h, by rw [← pow_add]; congr 1; omega⟩
    rw [Nat.succ_mul] at le
    obtain ⟨u, hu, ht⟩ := ih (r-h) (by omega)
    rw [pow_succ', Nat.succ_mul]
    refine ⟨extend f u, light f u hu, tiles f u ht (add_le_add le_rfl ?_)⟩
    change (L ^ min r h) ^ Fintype.card D ≤ _
    rw [pow_right_comm]
    exact Nat.pow_le_pow_right (NeZero.pos _) (min_le_right _ _)

end RadixEnumeration
end OAI.NumberTheory

end
end
