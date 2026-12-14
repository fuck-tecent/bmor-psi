import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part000Arcs
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part022Barrier
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part049Disc
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part052Basic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part055StepArrow

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

private lemma invProdEq57 {G : Type*} [Group G] (x y : G) : (x*y)⁻¹ = y⁻¹*x⁻¹ := mul_inv_rev _ _
private lemma zpowAdd57 {G : Type*} [Group G] (x : G) (m n : ℤ) : x ^ (m+n) = x ^ m * x ^ n := zpow_add _ _ _

-- OAI.NumberTheory.Transcendence.Groups.WeightedBasis
section

/-!
# A coordinate description of a cocharacter

We work with the convention: basis vectors are **columns**, and represent
a weighted basis simply as a pair of a weight vector and a GL element.
`weightedBasisHom` gives the corresponding cocharacter (conjugate of a diagonal).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

variable {n : Type*} [DecidableEq n] [Fintype n] {R : Type*} [CommRing R]

/-- A diagonal cocharacter. -/
def weightDiag (w : n → ℤ) : Rˣ →* GL n R :=
  ((diagonalRingHom n R).toMonoidHom.comp
    { toFun := fun x i => (x ^ w i).val
      map_one' := by ext i; simp
      map_mul' := fun x y => by ext i; simp [mul_zpow] }).toHomUnits

/-- Cocharacter in a given weighted basis. -/
def weightedBasisHom (w : n → ℤ) (b : GL n R) : Rˣ →* GL n R :=
  (MulAut.conj b).toMonoidHom.comp (weightDiag w)

variable (w : n → ℤ) (b : GL n R) (x : Rˣ)

lemma weightDiag_val :
    (weightDiag w x).val = diagonal (fun i => (x ^ w i).val) := rfl

lemma weightedBasisHom_apply :
    weightedBasisHom w b x = b * weightDiag w x * b⁻¹ := rfl

lemma map_weightDiag {S : Type*} [CommRing S] (σ : R →+* S) :
    GeneralLinearGroup.map σ (weightDiag w x) =
      weightDiag w (Units.map σ.toMonoidHom x) := by
  ext i j
  change σ ((weightDiag w x).val i j) = _
  rw [weightDiag_val, weightDiag_val, diagonal_apply, diagonal_apply, ← map_zpow]
  split_ifs
  · rfl
  · exact map_zero σ

lemma map_weightedBasisHom {S : Type*} [CommRing S] (σ : R →+* S) :
    GeneralLinearGroup.map σ (weightedBasisHom w b x) =
      weightedBasisHom w (GeneralLinearGroup.map σ b) (Units.map σ.toMonoidHom x) := by
  rw [weightedBasisHom_apply, weightedBasisHom_apply, map_mul, map_mul, map_weightDiag, map_inv]

lemma weightedBasisHom_mul (g : GL n R) :
    weightedBasisHom w (g * b) x = g * weightedBasisHom w b x * g⁻¹ := by
  simp [weightedBasisHom_apply, mul_assoc]

lemma det_weightDiag :
    (weightDiag w x).det = x ^ (∑ i, w i) := by
  have h (s : Finset n) : x ^ (∑ i ∈ s, w i) = ∏ i ∈ s, x ^ w i := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpowAdd57, ih]
  ext
  change (weightDiag w x).val.det = _
  rw [weightDiag_val, det_diagonal, h, Units.coe_prod]

lemma det_weightedBasisHom :
    (weightedBasisHom w b x).det = x ^ (∑ i, w i) := by
  rw [weightedBasisHom_apply, map_mul, map_mul, det_weightDiag, map_inv, mul_comm b.det,
    mul_inv_cancel_right]

lemma eq_weightedBasisHom_iff (a : GL n R) :
    a = weightedBasisHom w b x ↔
      ∀ i, a.val *ᵥ b.val.col i = (x ^ w i).val • b.val.col i := by
  rw [weightedBasisHom_apply, ← mul_left_inj b, inv_mul_cancel_right, Units.ext_iff,
    Units.val_mul, Units.val_mul, weightDiag_val, ← Matrix.ext_iff, forall_comm]
  refine forall_congr' fun i => ?_
  rw [funext_iff]
  refine forall_congr' fun j => ?_
  rw [mul_diagonal, mul_comm (b.val j i)]
  rfl

lemma weightedBasisHom_mulVec_col (i : n) :
    (weightedBasisHom w b x).val *ᵥ b.val.col i =
      (x ^ w i).val • b.val.col i :=
  (eq_weightedBasisHom_iff w b x _).mp rfl i

end OAI.NumberTheory.Transcendence.Groups

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.AuxiliaryEstimates
section

/-! # Further growth lemmas -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

open Filter

variable {ι : Type*} {u : Ultrafilter ι}

namespace LogScale

variable (r : LogScale u) {A : Type*}

section
variable [NormedField A]

lemma not_low_one : ¬ r.Low (1 : UltraGerm u A) := by
  change ¬ r.Low (seqGerm u (fun _ => (1 : A)))
  rw [low_seqGerm]
  rintro ⟨c, hc, h⟩
  obtain ⟨i, hi, hi'⟩ := (h.and (r.grows.eventually (eventually_gt_atTop 0))).exists
  rw [norm_one, Real.one_le_exp_iff] at hi
  exact (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) hi').not_ge hi

lemma bound_of_not_bound_inv {x : UltraGerm u A} {c : ℝ} (h : ¬ r.Bound x⁻¹ c) :
    r.Bound x (-c) := by
  induction x using Germ.inductionOn with | _ x =>
  rw [show (x : UltraGerm u A)⁻¹ = seqGerm u x⁻¹ from rfl, bound_seqGerm, ← Ultrafilter.eventually_not] at h
  refine (bound_seqGerm r x _).mpr ?_
  filter_upwards [h] with i hi
  rw [not_le, Pi.inv_apply, norm_inv] at hi
  rw [neg_mul, Real.exp_neg, ← inv_inv ‖x i‖]
  simpa only [one_div] using one_div_le_one_div_of_le (Real.exp_pos _) hi.le

lemma low_iff_not_sub_inv {x : UltraGerm u A} (hx : x ≠ 0) : r.Low x ↔ ¬ r.Sub x⁻¹ := by
  constructor
  · intro h k
    have := h.low_mul k
    rw [mul_inv_cancel₀ hx] at this
    exact r.not_low_one this
  · intro h
    change ¬ ∀ c, 0 < c → _ at h
    push Not at h
    obtain ⟨c, hc, h⟩ := h
    exact ⟨c, hc, r.bound_of_not_bound_inv h⟩

-- See also ExpScale.not_tiny_iff_inv for sequences.
lemma tiny_iff_not_mild_inv {x : UltraGerm u A} (hx : x ≠ 0) : r.Tiny x ↔ ¬ r.Mild x⁻¹ := by
  constructor
  · intro h k
    have := h.tiny_mul k
    rw [mul_inv_cancel₀ hx] at this
    exact r.not_low_one this.toLow
  · exact fun h c hc => r.bound_of_not_bound_inv fun k => h ⟨c, hc, k⟩

end

def pow (a : ℝ) (ha : 0 < a) : LogScale u :=
  ⟨fun i => r.height i ^ a, (tendsto_rpow_atTop ha).comp r.grows⟩

lemma pow_gap {a b : ℝ} (h : a < b) (c : ℝ) :
    ∀ᶠ i in u, c * r.height i ^ a ≤ r.height i ^ b := by
  filter_upwards [r.grows.eventually (eventually_gt_atTop 0),
    ((tendsto_rpow_atTop (sub_pos.mpr h)).comp r.grows).eventually
      (eventually_ge_atTop c)] with i hi hb
  change c ≤ r.height i ^ (b - a) at hb
  rwa [Real.rpow_sub hi, le_div_iff₀ (by positivity)] at hb

end LogScale

/-- Functoriality for a family of ring maps. -/
def flash (u : Ultrafilter ι) {A B : Type*} [Semiring A] [Semiring B] (f : ι → A →+* B) :
    UltraGerm u A →+* UltraGerm u B where
  toFun := Germ.map₂ (fun i a => f i a) (seqGerm u id)
  map_zero' := Germ.coe_eq.mpr (.of_forall (fun _ => map_zero _))
  map_one' := Germ.coe_eq.mpr (.of_forall (fun _ => map_one _))
  map_add' x y := by
    induction x using Germ.inductionOn; induction y using Germ.inductionOn
    apply Germ.coe_eq.mpr
    exact .of_forall (fun _ => map_add ..)
  map_mul' x y := by
    induction x using Germ.inductionOn; induction y using Germ.inductionOn
    apply Germ.coe_eq.mpr
    exact .of_forall (fun _ => map_mul ..)

lemma flash_fleck (u : Ultrafilter ι) {A B : Type*} [Semiring A] [Semiring B]
    (f : ι → A →+* B) (x : ι → A) :
    flash u f (seqGerm u x) = seqGerm u (fun i => f i (x i)) := rfl

end OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Weights
section

/-!
# Rescaling a basis by its weights

Multiply each basis vector of weight `w` by the `w`-th power of a common scalar. The bounds on
a profile and its maps in these coordinates allow polynomial growth in the original
coordinates. This change of basis is used for monodromy.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

open Filter Specialization Matrix

variable {ι I J P : Type*} {u : Ultrafilter ι}

section

variable [Fintype I] [DecidableEq I] {R : Type*} [CommRing R]

/-- Weight diagonal. -/
def beam (w : I → ℕ) : Rˣ →* GL I R :=
  Groups.weightDiag (fun i => (w i : ℤ))

lemma beam_val (w : I → ℕ) (a : Rˣ) :
    (beam w a).val = diagonal (fun i => a.val ^ w i) := by
  unfold beam
  simp only [Groups.weightDiag_val, zpow_natCast, Units.val_pow_eq_pow_val]

lemma map_beam {S : Type*} [CommRing S] (f : R →+* S) (w : I → ℕ) (a : Rˣ) :
    GeneralLinearGroup.map f (beam w a) =
      beam w (Units.map f.toMonoidHom a) :=
  Groups.map_weightDiag _ _ _

end

namespace LogScale

/-- The scalar represented by the height function. -/
def pulse (K : LogScale u) : (UltraGerm u ℂ)ˣ :=
  Units.mk0 (seqGerm u (fun i => (K.height i : ℂ))) (by
    intro h
    obtain ⟨_,e,hp⟩ := ((Germ.coe_eq.mp h).and
      (K.grows.eventually (eventually_gt_atTop 0))).exists
    exact hp.ne' (Complex.ofReal_eq_zero.mp e))

lemma pulse_val (K : LogScale u) :
    K.pulse.val = seqGerm u (fun i => (K.height i : ℂ)) := rfl

lemma mild_pulse (K : LogScale u) : K.log.Mild K.pulse.val := by
  refine ⟨1,one_pos,(K.bound_log _ _).mpr ?_⟩
  filter_upwards [K.grows.eventually (eventually_ge_atTop 0)] with i h
  simp [abs_of_nonneg h]

lemma low_pulse_inv (K : LogScale u) : K.log.Low K.pulse⁻¹.val := by
  refine ⟨1,one_pos,?_⟩
  rw [Units.val_inv_eq_inv_val, pulse_val]
  refine (K.bound_log (fun i => (K.height i : ℂ)⁻¹) _).mpr ?_
  filter_upwards [K.grows.eventually (eventually_ge_atTop 0)] with i h
  simp [abs_of_nonneg h, Real.rpow_neg h]

lemma All.stepUp {r s : LogScale u} {A : Type*} [Norm A]
    {M : Matrix I J (UltraGerm u A)} (h : r.All .mild M)
    (hrs : ∀ c : ℝ, ∀ᶠ i in u, c * r.height i ≤ s.height i) :
    s.All .sub M :=
  fun i j => (h i j).stepUp hrs

variable [Fintype I] [DecidableEq I]

lemma All.beam {r : LogScale u} {q : Regime} {a : (UltraGerm u ℂ)ˣ}
    (w : I → ℕ) (hone : r.Good q (1 : UltraGerm u ℂ)) (ha : r.Good q a.val) :
    r.All q (beam w a).val := by
  rw [beam_val]
  intro i j
  rw [diagonal_apply]
  split
  · induction w i with
    | zero => rw [pow_zero]; exact hone
    | succ n ih => rw [pow_succ]; exact ih.mul ha
  · exact r.good_zero

/-- An automorphism guarded for both directions. -/
structure Guard (r : LogScale u) (q : Regime) (a : GL I (UltraGerm u ℂ)) : Prop where
  val : r.All q a.val
  rev : r.All q a⁻¹.val

namespace Guard

variable {r s : LogScale u} {q : Regime} {a b : GL I (UltraGerm u ℂ)}

lemma mul (ha : r.Guard q a) (hb : r.Guard q b) :
    r.Guard q (a * b) :=
  ⟨ha.val.mul hb.val, by rw [invProdEq57]; exact hb.rev.mul ha.rev⟩

lemma inv (ha : r.Guard q a) : r.Guard q a⁻¹ :=
  ⟨ha.rev, by rw [inv_inv]; exact ha.val⟩

lemma one : r.Guard .sub (1 : GL I (UltraGerm u ℂ)) :=
  ⟨All.sub_one, All.sub_one⟩

lemma toMild (ha : r.Guard q a) : r.Guard .mild a :=
  ⟨ha.val.toMild, ha.rev.toMild⟩

lemma stepUp (ha : r.Guard .mild a)
    (hrs : ∀ c : ℝ, ∀ᶠ i in u, c * r.height i ≤ s.height i) :
    s.Guard .sub a :=
  ⟨ha.val.stepUp hrs, ha.rev.stepUp hrs⟩

lemma beam {x : (UltraGerm u ℂ)ˣ} (w : I → ℕ) (hone : r.Good q (1 : UltraGerm u ℂ))
    (hx : r.Good q x.val) (hx' : r.Good q x⁻¹.val) : r.Guard q (beam w x) :=
  ⟨All.beam w hone hx, by rw [← map_inv]; exact All.beam w hone hx'⟩

end Guard
end LogScale

/-- Choice of a growth-rate unit. -/
structure WeightScale (K : LogScale u) where
  base : (UltraGerm u ℂ)ˣ
  sub_ratio : K.log.Sub (base / K.pulse).val
  sub_ratio' : K.log.Sub (K.pulse / base).val

def LogScale.dial (K : LogScale u) : WeightScale K :=
  ⟨K.pulse,
    by rw [div_self']; exact K.log.sub_one,
    by rw [div_self']; exact K.log.sub_one⟩

variable {K S : LogScale u}
variable [Fintype I] [Fintype J] [Fintype P] [DecidableEq I] [DecidableEq J] [DecidableEq P]

namespace WeightScale

variable (d e : WeightScale K)

lemma mild : K.log.Mild d.base.val := by
  rw [← div_mul_cancel d.base K.pulse]
  exact d.sub_ratio.toMild.mul K.mild_pulse

lemma low_inv : K.log.Low d.base⁻¹.val := by
  rw [← inv_mul_cancel_left K.pulse d.base⁻¹, ← div_eq_mul_inv]
  exact K.low_pulse_inv.low_mul d.sub_ratio'

lemma ratio : K.log.Sub (d.base / e.base).val := by
  rw [← div_mul_div_cancel d.base K.pulse e.base]
  exact d.sub_ratio.mul e.sub_ratio'

/-- Matrix with diagonal entries `base ^ w`. -/
def D (w : I → ℕ) : GL I (UltraGerm u ℂ) :=
  beam w d.base

lemma mild_D (w : I → ℕ) : K.log.Guard .mild (d.D w) :=
  LogScale.Guard.beam _ K.log.mild_one d.mild d.low_inv.toSub.toMild

lemma cmp_D (w : I → ℕ) : K.log.Guard .sub ((d.D w)⁻¹ * e.D w) := by
  rw [D, D, ← map_inv, ← map_mul, mul_comm _ e.base, ← div_eq_mul_inv]
  exact LogScale.Guard.beam _ K.log.sub_one (e.ratio d)
    (by rw [inv_div]; exact d.ratio e)

variable (w : I → ℕ) (v : J → ℕ)

/-- Change to scaled basis. -/
def turn (M : Matrix J I (UltraGerm u ℂ)) : Matrix J I (UltraGerm u ℂ) :=
  (d.D v)⁻¹.val * M * (d.D w).val

lemma turn_apply (M : Matrix J I (UltraGerm u ℂ)) (i : J) (j : I) :
    d.turn w v M i j = d.base⁻¹.val ^ v i * M i j * d.base.val ^ w j := by
  unfold turn D
  rw [← map_inv, beam_val, beam_val, mul_diagonal, diagonal_mul]

lemma turn_one : d.turn w w 1 = 1 := by
  rw [turn, Matrix.mul_one]
  exact Units.inv_mul _

lemma turn_mul (t : P → ℕ) (M : Matrix J P (UltraGerm u ℂ)) (N : Matrix P I (UltraGerm u ℂ)) :
    d.turn w v (M * N) = d.turn t v M * d.turn w t N := by
  unfold turn
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (d.D t).val, Units.mul_inv, Matrix.one_mul]

lemma turn_add (M N : Matrix J I (UltraGerm u ℂ)) :
    d.turn w v (M + N) = d.turn w v M + d.turn w v N := by
  unfold turn
  rw [Matrix.mul_add, Matrix.add_mul]

lemma turn_smul (a : UltraGerm u ℂ) (M : Matrix J I (UltraGerm u ℂ)) :
    d.turn w v (a • M) = a • d.turn w v M := by
  unfold turn
  rw [Matrix.mul_smul, Matrix.smul_mul]

lemma undo_turn (M : Matrix J I (UltraGerm u ℂ)) :
    (d.D v).val * d.turn w v M * (d.D w)⁻¹.val = M := by
  unfold turn
  rw [← Matrix.mul_assoc _ _ (d.D w).val, ← Matrix.mul_assoc _ _ M, Units.mul_inv,
    Matrix.one_mul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

lemma turn_swing {M : Matrix J I (UltraGerm u ℂ)}
    (h : K.log.All .sub (d.turn w v M)) :
    K.log.All .sub (e.turn w v M) := by
  rw [← d.undo_turn w v M]
  rw [turn, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (d.D w)⁻¹.val]
  exact ((e.cmp_D d v).val.mul h).mul (d.cmp_D e w).val

lemma turn_sub {M : Matrix J I (UltraGerm u ℂ)}
    (h : K.log.All .sub M) (hw : PreservesWeights w v M) :
    K.log.All .sub (d.turn w v M) := by
  intro i j
  rw [turn_apply]
  by_cases hle : w j ≤ v i
  · obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hle
    rw [mul_right_comm, hn, pow_add, mul_comm _ (_ ^ n), mul_assoc _ _ (d.base.val ^ _),
      ← mul_pow, Units.inv_mul, one_pow, mul_one]
    have hp (k : ℕ) : K.log.Sub (d.base⁻¹.val ^ k) := by
      induction k with
      | zero => rw [pow_zero]; exact K.log.sub_one
      | succ k ih => rw [pow_succ]; exact ih.mul d.low_inv.toSub
    exact (hp _).mul (h i j)
  · rw [hw (by beta_reduce; omega), mul_zero, zero_mul]
    exact K.log.good_zero

/-- Change to scaled basis. -/
def dress (a : GL I (UltraGerm u ℂ)) : GL I (UltraGerm u ℂ) :=
  (d.D w)⁻¹ * a * d.D w

lemma dress_val (a : GL I (UltraGerm u ℂ)) :
    (d.dress w a).val = d.turn w w a.val := rfl

lemma dress_inv (a : GL I (UltraGerm u ℂ)) :
    d.dress w a⁻¹ = (d.dress w a)⁻¹ := by
  unfold dress
  rw [invProdEq57, invProdEq57, inv_inv, mul_assoc]

lemma dress_mul (a b : GL I (UltraGerm u ℂ)) :
    d.dress w (a * b) = d.dress w a * d.dress w b :=
  Units.ext <| d.turn_mul w w w a.val b.val

lemma undress (a : GL I (UltraGerm u ℂ)) :
    d.D w * d.dress w a * (d.D w)⁻¹ = a :=
  Units.ext <| d.undo_turn w w a.val

lemma dress_swing {a : GL I (UltraGerm u ℂ)} (h : K.log.Guard .sub (d.dress w a)) :
    K.log.Guard .sub (e.dress w a) :=
  ⟨d.turn_swing e _ _ h.val, by
    rw [← dress_inv]
    exact d.turn_swing e _ _ ((d.dress_inv w a) ▸ h.rev :
      K.log.All .sub (d.dress w a⁻¹).val)⟩

lemma dress_sub {a : GL I (UltraGerm u ℂ)} (h : K.log.Guard .sub a) (hw : PreservesWeights w w a.val) :
    K.log.Guard .sub (d.dress w a) :=
  ⟨d.turn_sub _ _ h.val hw, by
    rw [← dress_inv]; exact d.turn_sub _ _ h.rev hw.inv⟩

lemma mild_of_dress {a : GL I (UltraGerm u ℂ)} (h : K.log.Guard .sub (d.dress w a)) :
    K.log.Guard .mild a := by
  rw [← d.undress w a]
  exact ((d.mild_D w).mul h.toMild).mul (d.mild_D w).inv

end WeightScale

namespace Profile

/-- Broader version which allows polynomial-sized dormant coordinates:
their scaled versions are required to be subpower as before. -/
structure ScaledTame (d : WeightScale K) (S : LogScale u) (N : ℕ) (X : Profile u I) : Prop where
  wt_le : ∀ i, X.wt i ≤ N
  act_le : ∀ i, X.act.degree i ≤ N
  dorm_le : ∀ i, X.dorm.degree i ≤ N
  act : S.Guard .mild X.act.basis
  dorm : K.log.Guard .sub (d.dress X.wt X.dorm.basis)

/-- Broader version which allows polynomial-sized matrices. -/
structure ScaledArrow (d : WeightScale K) (S : LogScale u) (X : Profile u I) (Y : Profile u J)
    (M : Matrix J I (UltraGerm u ℤ)) : Prop where
  bound : K.log.All .sub (d.turn X.wt Y.wt (M.map (glow u)))
  act : ∀ i j, X.act.degree j < Y.act.degree i →
    K.Tiny (X.act.Twist Y.act (M.map (glow u)) i j)
  dorm : ∀ i j, X.dorm.degree j < Y.dorm.degree i →
    S.Low (X.dorm.Twist Y.dorm (M.map (glow u)) i j)

variable {d : WeightScale K}
variable {N : ℕ} {X : Profile u I} {Y : Profile u J}
variable {M : Matrix J I (UltraGerm u ℤ)}

lemma ScaledTame.swing (h : X.ScaledTame d S N) (e : WeightScale K) : X.ScaledTame e S N :=
  ⟨h.wt_le, h.act_le, h.dorm_le, h.act, d.dress_swing e _ h.dorm⟩

lemma ScaledTame.mild (h : X.ScaledTame d S N) :
    K.log.Guard .mild X.dorm.basis :=
  d.mild_of_dress _ h.dorm

lemma Tame.dial (h : X.Tame K S N) (e : WeightScale K) : X.ScaledTame e S N :=
  ⟨h.wt_le, h.act_le, h.dorm_le, ⟨h.act_mat,h.act_coor⟩,
    e.dress_sub _ ⟨h.dorm_mat,h.dorm_coor⟩ h.dorm_gate⟩

lemma ScaledArrow.swing (h : X.ScaledArrow d S Y M) (e : WeightScale K) :
    X.ScaledArrow e S Y M :=
  ⟨d.turn_swing e _ _ h.bound, h.act, h.dorm⟩

lemma Arrow.dial (h : X.Arrow K S Y M) (e : WeightScale K) : X.ScaledArrow e S Y M where
  bound := e.turn_sub _ _ h.bound.glow (by
    intro i j hij
    rw [Matrix.map_apply, h.wt hij, map_zero])
  act := h.act
  dorm := h.dorm

lemma ScaledArrow.one : X.ScaledArrow d S X 1 :=
  Arrow.one.dial _

end Profile

/-! ## Constructing dials -/

/-- Passing sequence of units to germs. -/
def unitGerm (u : Ultrafilter ι) {R : Type*} [Monoid R] (x : ι → Rˣ) : (UltraGerm u R)ˣ :=
  ⟨seqGerm u (fun i => (x i).val), seqGerm u (fun i => ((x i)⁻¹).val),
    Germ.coe_eq.mpr (.of_forall fun i => Units.mul_inv (x i)),
    Germ.coe_eq.mpr (.of_forall fun i => Units.inv_mul (x i))⟩

lemma matrixGerm_beam (u : Ultrafilter ι) {R : Type*} [CommRing R]
    (x : ι → Rˣ) (w : I → ℕ) :
    matrixGerm u (fun i => (beam w (x i)).val) = (beam w (unitGerm u x)).val := by
  simp only [beam_val]
  ext i j
  simp only [matrixGerm_apply, diagonal_apply]
  split
  · rfl
  · rfl

lemma LogScale.sub_pulse (K : LogScale u) : K.Sub K.pulse.val := by
  rw [pulse_val, sub_seqGerm]
  intro c hc
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (K.grows.const_mul_atTop hc)).eventually (ge_mem_nhds hc)
  filter_upwards [h, K.grows.eventually (eventually_ge_atTop 0)] with i hi hi'
  simp only [Function.comp_apply, pow_one, Real.exp_neg, ← div_eq_mul_inv] at hi
  have := (div_le_iff₀ (Real.exp_pos _)).mp hi
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hi']
  exact le_of_mul_le_mul_left this hc

lemma LogScale.sub_pulse_inv (K : LogScale u) : K.Sub K.pulse⁻¹.val := by
  rw [Units.val_inv_eq_inv_val, pulse_val]
  refine K.sub_of_bounded (x := fun i => (K.height i : ℂ)⁻¹) 1 ?_
  filter_upwards [K.grows.eventually (eventually_ge_atTop 1)] with i h
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
  exact inv_le_one_of_one_le₀ (h.trans (le_abs_self _))

/-- Using `k * log k` per weight. -/
def LogScale.tall (K : LogScale u) : WeightScale K where
  base := K.pulse * K.log.pulse
  sub_ratio := by
    rw [mul_div_cancel_left]
    exact K.log.sub_pulse
  sub_ratio' := by
    rw [← inv_div, mul_div_cancel_left]
    exact K.log.sub_pulse_inv

lemma LogScale.tall_eq (K : LogScale u) (x : ι → ℂˣ)
    (h : ∀ᶠ i in u, (x i).val = K.height i * K.log.height i) :
    K.tall.base = unitGerm u x :=
  Units.ext (Germ.coe_eq.mpr h).symm

/-- Passing a sequence of automorphisms to germs. -/
def linearGerm (u : Ultrafilter ι) {R : Type*} [CommRing R] :
    (ι → GL I R) →* GL I (UltraGerm u R) where
  toFun a := ⟨matrixGerm u (fun i => (a i).val), matrixGerm u (fun i => (a i)⁻¹.val),
    by rw [← matrixGerm_mul]; simpa only [Units.mul_inv] using matrixGerm_one (I := I) (A := R) u,
    by rw [← matrixGerm_mul]; simpa only [Units.inv_mul] using matrixGerm_one (I := I) (A := R) u⟩
  map_one' := Units.ext (matrixGerm_one u)
  map_mul' a b := Units.ext (matrixGerm_mul u (fun i => (a i).val) (fun i => (b i).val))

section

variable (u : Ultrafilter ι) {R : Type*} [CommRing R] (a b : ι → GL I R)

lemma linearGerm_val : (linearGerm u a).val = matrixGerm u (fun i => (a i).val) := rfl

lemma linearGerm_mul : linearGerm u (fun i => a i * b i) = linearGerm u a * linearGerm u b :=
  map_mul (linearGerm u) a b

lemma linearGerm_inv : linearGerm u (fun i => (a i)⁻¹) = (linearGerm u a)⁻¹ :=
  map_inv (linearGerm u) a

lemma linearGerm_congr {u : Ultrafilter ι} {a b : ι → GL I R} (h : a =ᶠ[u] b) : linearGerm u a = linearGerm u b :=
  Units.ext (matrixGerm_congr (h.mono fun _ => congrArg Units.val))

lemma linearGerm_beam (x : ι → Rˣ) (w : I → ℕ) :
    linearGerm u (fun i => beam w (x i)) = beam w (unitGerm u x) :=
  Units.ext (matrixGerm_beam u x w)

end

end OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.WeightCut.Shift
section

/-!
# Weight shift sizes

Our finite windows on the full bus slide by a fixed number of bits per unit weight.
This amounts to a power-of-two choice of the growth unit in a MovingFlags dial.

Scalar bookkeeping here, for both cube interpolation (Cylinder) and finale profiles
(MovingFlags).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.WeightCut

open MovingFlags Filter Topology

/-- A weight increment slides the origin by this many bits. The slightly
larger tick size supplies enough resolution for cylinder interpolation.
Asymptotically one tick count times log(2)/log(k) tends to 1. -/
def tick (k : ℝ) : ℕ := ⌈(Real.log k + Real.log (Real.log k)) / Real.log 2⌉₊

def radius (R : ℕ) (k : ℝ) : ℕ := tick k * R

/-- Width in bits of the finite band. -/
def band (R : ℕ) (k : ℝ) : ℕ := radius R k + radius R k

lemma radius_add (R w : ℕ) (k : ℝ) :
    radius (R + w) k = radius R k + radius w k := mul_add ..

lemma radius_mono {R R' : ℕ} (h : R ≤ R') (k : ℝ) :
    radius R k ≤ radius R' k := Nat.mul_le_mul_left _ h

private lemma L : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma tick_tendsto :
    Tendsto (fun k => tick k * Real.log 2 / Real.log k) atTop (𝓝 1) := by
  let f (k : ℝ) := Real.log k + Real.log (Real.log k)
  have hf : Tendsto f atTop atTop :=
    Real.tendsto_log_atTop.atTop_add_atTop
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  have ht : Tendsto (fun k => tick k / (f k / Real.log 2)) atTop (𝓝 1) :=
    tendsto_nat_ceil_div_atTop.comp (hf.atTop_div_const L)
  have hu : Tendsto (fun k => f k / Real.log k) atTop (𝓝 1) := by
    refine Tendsto.congr' ?_ (show Tendsto (fun k =>
      1 + Real.log (Real.log k) / Real.log k) _ (𝓝 1) from ?_)
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with k hk
      rw [show f k = Real.log k + Real.log (Real.log k) from rfl, add_div, div_self (Real.log_pos hk).ne']

    · simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.add
        (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop)
  have := ht.mul hu
  rw [one_mul] at this
  apply this.congr'
  filter_upwards [hf.eventually (eventually_gt_atTop 0)] with k hk
  rw [div_div_eq_mul_div, ← mul_div_assoc, div_mul_cancel₀ _ hk.ne']

lemma radius_tendsto (R : ℕ) :
    Tendsto (fun k => radius R k * Real.log 2 / Real.log k) atTop (𝓝 (R : ℝ)) := by
  have := tick_tendsto.const_mul (R : ℝ)
  rw [mul_one] at this
  apply this.congr
  intro k
  rw [radius, Nat.cast_mul, ← mul_div_assoc, ← mul_assoc, mul_comm (R : ℝ)]

lemma band_tendsto (R : ℕ) :
    Tendsto (fun k => band R k * Real.log 2 / Real.log k) atTop
      (𝓝 (2 * (R : ℝ))) := by
  simp only [band, ← radius_add]
  simpa only [Nat.cast_add, two_mul] using radius_tendsto (R + R)

lemma power_lower (c : ℝ) : ∀ᶠ k in atTop, c * k ≤ (2 : ℝ) ^ tick k := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop c)] with k hk hk'
  have hk₀ : 0 < k := one_pos.trans hk
  refine (mul_le_mul_of_nonneg_right hk' hk₀.le).trans ?_
  rw [mul_comm, ← Real.log_le_log_iff (mul_pos hk₀ (Real.log_pos hk)) (by positivity),
    Real.log_mul hk₀.ne' (Real.log_pos hk).ne', Real.log_pow, ← div_le_iff₀ L]
  exact Nat.le_ceil _

lemma power_tendsto : Tendsto (fun k => (2 : ℝ) ^ tick k) atTop atTop := by
  apply tendsto_atTop_mono' _ _ tendsto_id
  filter_upwards [power_lower 1] with k hk
  simpa using hk

variable {ι : Type*} {u : Ultrafilter ι}

/-- Power-of-two scale. -/
def dial (K : LogScale u) : WeightScale K where
  base := unitGerm u (fun i => Units.mk0 ((2 : ℂ) ^ tick (K.height i)) (by simp))
  sub_ratio := by
    rw [Units.val_div_eq_div_val]
    refine (K.log.sub_seqGerm (fun i =>
      (2 : ℂ) ^ tick (K.height i) / (K.height i : ℂ))).mpr ?_
    intro c hc
    filter_upwards [K.grows.eventually (eventually_gt_atTop (1 : ℝ)),
      (tick_tendsto.comp K.grows).eventually
        (ge_mem_nhds (lt_add_of_pos_left (1 : ℝ) hc))] with i hi he
    have h : 0 < K.height i := one_pos.trans hi
    rw [norm_div, Complex.norm_real, norm_pow, Complex.norm_ofNat,
      Real.norm_of_nonneg h.le, div_le_iff₀ h,
      ← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (Real.exp_pos _).ne' h.ne', Real.log_pow, Real.log_exp]
    simpa only [LogScale.log, add_mul, one_mul] using (div_le_iff₀ (Real.log_pos hi)).mp he
  sub_ratio' := by
    rw [Units.val_div_eq_div_val]
    refine K.log.sub_of_bounded
      (x := fun i => (K.height i : ℂ) / (2 : ℂ) ^ tick (K.height i)) 1 ?_
    filter_upwards [K.grows.eventually (eventually_gt_atTop (0 : ℝ)),
      K.grows.eventually (power_lower 1)] with i hi he
    simpa [abs_of_pos hi, div_le_iff₀] using he

lemma dial_val (K : LogScale u) :
    (dial K).base.val = seqGerm u (fun i => (2 : ℂ) ^ tick (K.height i)) := rfl

lemma dial_pow (K : LogScale u) (w : ℕ) :
    (dial K).base.val ^ w = seqGerm u (fun i => (2 : ℂ) ^ radius w (K.height i)) := by
  simp only [dial_val, radius, pow_mul]
  rfl

/-- Bit offset for a band of width `band R k`. -/
def start (R w : ℕ) (k : ℝ) (N : ℕ) : ℕ :=
  N - radius R k + radius w k

section
variable {R w N : ℕ} {k : ℝ}

lemma start_end (h : band R k ≤ N) :
    start R w k N + band R k = N + radius (R + w) k := by
  rw [start, radius_add]
  unfold band at *
  omega

lemma start_le (hw : w ≤ R) (h : band R k ≤ N) :
    start R w k N ≤ N := by
  have := radius_mono hw k
  unfold start
  unfold band at h
  omega

lemma end_le (hw : w ≤ R) (h : band R k ≤ N) :
    start R w k N + band R k ≤ N + N :=
  Nat.add_le_add (start_le hw h) h

end

lemma radius_lower (c : ℝ) :
    ∀ᶠ R in atTop, ∀ᶠ k in atTop, ⌈c * Real.log k⌉₊ ≤ radius R k := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (c * Real.log 2))] with R hR
  filter_upwards [(radius_tendsto R).eventually (le_mem_nhds hR),
    eventually_gt_atTop (1 : ℝ)] with k hk hk'
  rw [Nat.ceil_le]
  apply le_of_mul_le_mul_right _ L
  rw [mul_right_comm]
  exact (le_div_iff₀ (Real.log_pos hk')).mp hk

lemma band_upper (R : ℕ) : ∀ᶠ k in atTop, (band R k : ℝ) ≤ k := by
  have h := (band_tendsto R).mul Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  rw [mul_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds L), eventually_gt_atTop (1 : ℝ)] with k hk hk'
  rw [← mul_div_assoc, div_mul_cancel₀ _ (Real.log_pos hk').ne',
    div_le_iff₀ (show 0 < id k from one_pos.trans hk'), mul_comm (Real.log 2)] at hk
  exact le_of_mul_le_mul_right hk L

lemma start_ratio (R v w : ℕ) (K : LogScale u) (N : ι → ℕ) :
    seqGerm u (fun i =>
      (2 : ℂ) ^ start R v (K.height i) (N i) / (2 : ℂ) ^ start R w (K.height i) (N i)) =
        (dial K).base.val ^ v / (dial K).base.val ^ w := by
  simp only [start, dial_pow, pow_add,
    mul_div_mul_left _ _ (pow_ne_zero _ (two_ne_zero' ℂ))]
  rfl

/-- Matrix entries are rescaled by powers of two determined by bit offsets. -/
lemma turn_entry (R : ℕ) (K : LogScale u) (N : ι → ℕ)
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (w : I → ℕ) (v : J → ℕ) (M : Matrix J I (UltraGerm u ℂ)) (j i) :
    (dial K).turn w v M j i =
      M j i * seqGerm u (fun t =>
        (2 : ℂ) ^ start R (w i) (K.height t) (N t) /
          (2 : ℂ) ^ start R (v j) (K.height t) (N t)) := by
  rw [WeightScale.turn_apply, start_ratio, Units.val_inv_eq_inv_val, inv_pow, div_eq_mul_inv]
  ac_rfl

end OAI.NumberTheory.Transcendence.Schanuel.WeightCut

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Decay
section

/-!
# Generic exponents for exponential decay

For a monotone observable on scalar germs, the value at `exp (-a * K ^ β)` is independent of
`a > 0` for all but countably many exponents `0 < β < 1`. The open intervals of possible jumps
for distinct exponents are disjoint. The decay estimates also control changes of basis in both
flags.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

open Filter Matrix

variable {ι I J : Type*} {u : Ultrafilter ι}

lemma IntermediateScale.pow (K : LogScale u) {β : ℝ} (lo : 0 < β) (hi : β < 1) :
    IntermediateScale K (K.pow β lo) where
  lower c := by
    have h : (fun t : ℝ => c * Real.log t) =o[atTop] (fun t => t ^ β) :=
      (isLittleO_log_rpow_atTop lo).const_mul_left _
    filter_upwards [K.grows.eventually (h.bound one_pos),
      K.grows.eventually (eventually_ge_atTop 0)] with i hi hi'
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hi' _), one_mul] at hi
    exact (le_abs_self _).trans hi
  upper c := by
    filter_upwards [K.pow_gap hi c] with i h
    rw [Real.rpow_one] at h
    exact h

namespace LogScale

variable (S : LogScale u)

def shade (c : ℝ) : UltraGerm u ℂ :=
  seqGerm u (fun i => (Real.exp (-c * S.height i) : ℂ))

lemma shade_add (a b : ℝ) : S.shade (a+b) = S.shade a * S.shade b :=
  Germ.coe_eq.mpr (.of_forall fun i => by
    change (Real.exp _ : ℂ) = _ * _
    rw [neg_add, add_mul, Real.exp_add, Complex.ofReal_mul])

lemma shade_zero : S.shade 0 = 1 :=
  Germ.coe_eq.mpr (.of_forall fun i => by change (Real.exp _ : ℂ) = 1; simp)

lemma shade_neg_mul (a : ℝ) : S.shade (-a) * S.shade a = 1 := by
  rw [← shade_add, neg_add_cancel, shade_zero]

lemma bound_shade (a : ℝ) : S.Bound (S.shade a) (-a) :=
  (S.bound_seqGerm _ _).mpr (.of_forall fun _ => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])

lemma low_shade {a : ℝ} (ha : 0 < a) : S.Low (S.shade a) :=
  ⟨a, ha, S.bound_shade _⟩

lemma mild_shade (a : ℝ) : S.Mild (S.shade a) :=
  ⟨max (-a) 1, by positivity, (S.bound_shade _).mono (le_max_left _ _)⟩

variable {S} {K : LogScale u}

lemma Good.factor_shade {x : UltraGerm u ℂ} (hx : S.Low x) :
    ∃ a : ℝ, 0 < a ∧ ∃ y, S.Low y ∧ x = y * S.shade a := by
  obtain ⟨c, hc, h⟩ := hx
  refine ⟨c/2, half_pos hc, x * S.shade (-(c/2)), ⟨c/2, half_pos hc, ?_⟩, ?_⟩
  · exact (h.mul (S.bound_shade _)).mono (by linarith)
  · rw [mul_assoc, shade_neg_mul, mul_one]

lemma Good.shade {x : UltraGerm u ℂ} (hx : S.Mild x) :
    ∀ᶠ a in (atTop : Filter ℝ), S.Low (S.shade a * x) := by
  obtain ⟨c, _, h⟩ := hx
  filter_upwards [eventually_ge_atTop (c+1)] with a ha
  exact ⟨1, one_pos, ((S.bound_shade _).mul h).mono (by linarith)⟩

lemma All.shade [Finite I] [Finite J] {M : Matrix I J (UltraGerm u ℂ)} (h : S.All .mild M)
    (hs : IntermediateScale K S) :
    ∀ᶠ a in (atTop : Filter ℝ), K.log.All .sub (S.shade a • M) :=
  eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (h i j).shade.mono fun _ h => (h.stepDn hs.lower).toLow.toSub

lemma Guard.shade [Fintype I] [DecidableEq I] {g : GL I (UltraGerm u ℂ)}
    (h : S.Guard .mild g) (hs : IntermediateScale K S) :
    ∀ᶠ a in (atTop : Filter ℝ),
      K.log.All .sub (S.shade a • g.val) ∧ K.log.All .sub (S.shade a • g⁻¹.val) :=
  (h.val.shade hs).and (h.rev.shade hs)

lemma Good.shade_cross {r : LogScale u} {x : UltraGerm u ℂ} (hx : S.Low x)
    (h : ∀ c : ℝ, ∀ᶠ i in u, c * r.height i ≤ S.height i)
    (a : ℝ) :
    ∃ y, r.Tiny y ∧ x = y * r.shade a :=
  ⟨x * r.shade (-a), (hx.stepDn h).tiny_mul (r.mild_shade _),
    by rw [mul_assoc, shade_neg_mul, mul_one]⟩

lemma shade_sub (hs : IntermediateScale K S) {c : ℝ} (hc : 0 < c) :
    K.log.Sub (S.shade c) :=
  ((S.low_shade hc).stepDn hs.lower).toLow.toSub

/-- A subpower factor in a quotient of shades. -/
lemma shade_factor (hs : IntermediateScale K S) {a b : ℝ} (hle : a ≤ b) :
    ∃ y, K.log.Sub y ∧ S.shade b = y * S.shade a := by
  obtain h|rfl := hle.lt_or_eq
  · exact ⟨_, shade_sub hs (sub_pos.mpr h), by rw [← shade_add, sub_add_cancel]⟩
  · exact ⟨_, K.log.sub_one, (one_mul _).symm⟩

lemma pow_shade_factor {β γ : ℝ} (hβ : 0 < β) (hγ : γ < 1) (h : β < γ)
    (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ y, K.log.Sub y ∧
      (K.pow γ (hβ.trans h)).shade b = y * (K.pow β hβ).shade a := by
  obtain ⟨y,hy,eq⟩ := ((K.pow γ (hβ.trans h)).low_shade hb).shade_cross
    (r := K.pow β hβ) (K.pow_gap h) a
  exact ⟨y,(hy.toLow.stepDn (IntermediateScale.pow K hβ (h.trans hγ)).lower).toLow.toSub,eq⟩

/-- A real-valued readout antitone with further multiplication by
subpower scalars cannot, for generic β, distinguish between the positive
powers of exp(−k^β). -/
lemma generic_shade
    (read : UltraGerm u ℂ → ℝ)
    (h : ∀ x y, K.log.Sub x → K.log.Sub y → read (y*x) ≤ read x) :
    ∃ E : Set ℝ, E.Countable ∧
      ∀ β ∉ E, ∀ lo : 0 < β, β < 1 →
        ∀ a : ℝ, 0 < a →
          read ((K.pow β lo).shade a) = read ((K.pow β lo).shade 1) := by
  -- Jump intervals are pairwise disjoint as β varies.
  let J (β : ℝ) : Set ℝ :=
    ⋃ (lo : 0 < β) (a : ℝ) (_ : 0 < a) (b : ℝ) (_ : 0 < b),
      Set.Ioo (read ((K.pow β lo).shade a)) (read ((K.pow β lo).shade b))
  let E := {β | β < 1 ∧ (J β).Nonempty}
  have dis {β γ : ℝ} (hlt : β < γ) (hγ : γ < 1) : Disjoint (J β) (J γ) := by
    rw [Set.disjoint_left]
    intro r h₁ h₂
    simp only [J, Set.mem_iUnion, Set.mem_Ioo] at h₁ h₂
    obtain ⟨lo, a, ha, _, _, ha', _⟩ := h₁
    obtain ⟨_, _, _, b, hb, _, hb'⟩ := h₂
    obtain ⟨y,hy,eq⟩ := pow_shade_factor (K := K) lo hγ hlt a hb
    rw [eq] at hb'
    exact (ha'.trans hb').not_ge
      (h _ _ (shade_sub (IntermediateScale.pow K lo (hlt.trans hγ)) ha) hy)
  refine ⟨E, Set.PairwiseDisjoint.countable_of_isOpen (s := J) ?_ ?_ (fun _ h => h.2),
    fun β hβ lo hi a ha => ?_⟩
  · intro β hβ γ hγ hne
    rcases hne.lt_or_gt with lt|gt
    · exact dis lt hγ.1
    · exact (dis gt hβ.1).symm
  · intro β _
    unfold J
    exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
      isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_Ioo
  · have ge (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
        read ((K.pow β lo).shade d) ≤ read ((K.pow β lo).shade c) := by
      by_contra! lt
      obtain ⟨r, hr⟩ := exists_between lt
      apply hβ
      refine ⟨hi, r, ?_⟩
      simp only [J, Set.mem_iUnion]
      exact ⟨lo,c,hc,d,hd,hr⟩
    exact (ge _ _ one_pos ha).antisymm (ge _ _ ha one_pos)

end LogScale

/-! ## The two modes in scaled coordinates

For each of the two modes (active/dormant) we have a shade function,
allowing us to multiply by small scalars to obtain subpower matrices even
when the profile uses bigger ones. The dormant shade is just unity, since
we have better frame control.
-/

inductive Mode
| active
| dormant

namespace Mode

open Specialization

variable (m : Mode) (K S : LogScale u)

def shade (m : Mode) (S : LogScale u) (a : ℝ) : UltraGerm u ℂ :=
  match m with
  | .active => S.shade a
  | .dormant => 1

lemma shade_add (a b : ℝ) :
    m.shade S (a+b) = m.shade S a * m.shade S b := by
  cases m
  · exact S.shade_add a b
  · exact (one_mul _).symm

/-- Allowed error. -/
def Noise (m : Mode) (K S : LogScale u) (x : UltraGerm u ℂ) : Prop :=
  match m with
  | .active => K.Tiny x
  | .dormant => S.Low x

lemma noise_zero : m.Noise K S 0 := by
  cases m
  · exact K.good_zero
  · exact S.good_zero

variable {K S}

lemma shade_sub (hs : IntermediateScale K S) {a : ℝ} (ha : 0 < a) :
    K.log.Sub (m.shade S a) := by
  cases m
  · exact LogScale.shade_sub hs ha
  · exact K.log.sub_one

variable {m}

lemma Noise.mul (hs : IntermediateScale K S) {x y : UltraGerm u ℂ}
    (hx : m.Noise K S x) (hy : K.log.Mild y) :
    m.Noise K S (y*x) := by
  cases m
  · exact (((hy.stepUp hs.lower).toMild.stepUp hs.upper).toMild).mul_tiny hx
  · exact (hy.stepUp hs.lower).mul_low hx

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Ready to use a scaled frame if multiplying by this shade works. -/
def Ready (m : Mode) (K S : LogScale u) (a : ℝ) (g : GL I (UltraGerm u ℂ)) : Prop :=
  0 < a ∧ K.log.All .sub (m.shade S a • g.val) ∧ K.log.All .sub (m.shade S a • g⁻¹.val)

lemma ready_active (hs : IntermediateScale K S) {g : GL I (UltraGerm u ℂ)} (h : S.Guard .mild g) :
    ∀ᶠ a in atTop, active.Ready K S a g :=
  (eventually_gt_atTop 0).and (h.shade hs)

lemma ready_dormant {g : GL I (UltraGerm u ℂ)} (h : K.log.Guard .sub g)
    {a} (ha : 0 < a) : dormant.Ready K S a g := by
  unfold Ready
  rw [shade, one_smul, one_smul]
  exact ⟨ha,h.val,h.rev⟩

lemma Ready.perturb {g h : GL I (UltraGerm u ℂ)} {a}
    (hg : m.Ready K S a g) (hh : K.log.Guard .sub h) :
    m.Ready K S a (g * h) := by
  refine ⟨hg.1,?_,?_⟩
  · rw [Units.val_mul, ← Matrix.smul_mul]
    exact hg.2.1.mul hh.val
  · rw [invProdEq57, Units.val_mul, ← Matrix.mul_smul]
    exact hh.rev.mul hg.2.2

/-- Scaled arrow criterion. -/
structure Arrow (m : Mode) (K S : LogScale u)
    (F : Frame I (UltraGerm u ℂ)) (G : Frame J (UltraGerm u ℂ))
    (M : Matrix J I (UltraGerm u ℂ)) : Prop where
  bound : K.log.All .sub M
  noise : ∀ i j, F.degree j < G.degree i → m.Noise K S (F.Twist G M i j)

lemma Arrow.strict {F : Frame I (UltraGerm u ℂ)} {G : Frame J (UltraGerm u ℂ)}
    {M : Matrix J I (UltraGerm u ℂ)}
    (hb : K.log.All .sub M) (h : F.Arrow G M) :
    m.Arrow K S F G M :=
  ⟨hb, fun i j hij => by rw [h (by beta_reduce; omega)]; exact noise_zero ..⟩

lemma Arrow.one {F : Frame I (UltraGerm u ℂ)} :
    m.Arrow K S F F 1 :=
  .strict LogScale.All.sub_one (by
    unfold Frame.Arrow
    rw [Frame.twist_one]
    exact ShiftGE.one)

/-- Original frame. -/
def frame (m : Mode) (X : Profile u I) : Frame I (UltraGerm u ℂ) :=
  match m with
  | .active => X.act
  | .dormant => X.dorm

/-- Scaled frame. -/
def scaled (m : Mode) (d : WeightScale K) (X : Profile u I) : Frame I (UltraGerm u ℂ) :=
  ⟨(m.frame X).degree, d.dress X.wt (m.frame X).basis⟩

variable {N : ℕ} {d : WeightScale K} {X : Profile u I} {Y : Profile u J}

lemma degree_le (m : Mode) (h : X.ScaledTame d S N) :
    ∀ i, (m.scaled d X).degree i ≤ N := by
  cases m
  · exact h.act_le
  · exact h.dorm_le

lemma ready_scaled (m : Mode) (hs : IntermediateScale K S)
    (h : X.ScaledTame d S N) :
    ∀ᶠ a in atTop, m.Ready K S a (m.scaled d X).basis := by
  cases m
  · have hD := ((d.mild_D X.wt).stepUp hs.lower).toMild
    exact ready_active hs ((hD.inv.mul h.act).mul hD)
  · exact (eventually_gt_atTop 0).mono fun _ ha => ready_dormant h.dorm ha

lemma twist_turn (m : Mode) (d : WeightScale K) (X : Profile u I) (Y : Profile u J)
    (M : Matrix J I (UltraGerm u ℂ)) :
    (m.scaled d X).Twist (m.scaled d Y) (d.turn X.wt Y.wt M) =
      d.turn X.wt Y.wt ((m.frame X).Twist (m.frame Y) M) := by
  change (d.dress Y.wt (m.frame Y).basis)⁻¹.val *
    d.turn X.wt Y.wt M * (d.dress X.wt (m.frame X).basis).val = _
  rw [← WeightScale.dress_inv, Frame.Twist, d.turn_mul _ _ X.wt,
    d.turn_mul _ _ Y.wt]
  rfl

lemma arrow_scaled (m : Mode) (hs : IntermediateScale K S)
    {M : Matrix J I (UltraGerm u ℤ)} (h : X.ScaledArrow d S Y M) :
    m.Arrow K S (m.scaled d X) (m.scaled d Y)
      (d.turn X.wt Y.wt (M.map (glow u))) := by
  refine ⟨h.bound,fun i j hij => ?_⟩
  rw [twist_turn, d.turn_apply, mul_right_comm]
  apply Noise.mul hs
  · cases m
    · exact h.act i j hij
    · exact h.dorm i j hij
  · have pow {x : UltraGerm u ℂ} (hx : K.log.Mild x) (n : ℕ) : K.log.Mild (x^n) := by
      induction n with
      | zero => rw [pow_zero]; exact K.log.mild_one
      | succ n ih => rw [pow_succ]; exact ih.mul hx
    exact (pow d.low_inv.toSub.toMild _).mul (pow d.mild _)

private lemma section_aux (m : Mode) (hs : IntermediateScale K S) (d : WeightScale K)
    (R : Matrix I J (UltraGerm u ℂ) → Prop)
    (ha : ∃ P, R P ∧ S.All .mild P ∧ Y.act.Arrow X.act P)
    (hd : ∃ P, R P ∧ K.log.All .sub P ∧ PreservesWeights Y.wt X.wt P ∧ Y.dorm.Arrow X.dorm P) :
    ∃ a > (0 : ℝ), ∃ P, R P ∧
      m.Arrow K S (m.scaled d Y) (m.scaled d X)
        (m.shade S a • d.turn Y.wt X.wt P) := by
  have : ∃ a > (0 : ℝ), ∃ P, R P ∧ (m.frame Y).Arrow (m.frame X) P ∧
      K.log.All .sub (m.shade S a • d.turn Y.wt X.wt P) := by
    cases m
    · obtain ⟨P,hP,gP,arr⟩ := ha
      have gY := ((d.mild_D Y.wt).stepUp hs.lower).toMild
      have gX := ((d.mild_D X.wt).stepUp hs.lower).toMild
      obtain ⟨a,hg,hpos⟩ := ((((gX.rev.mul gP).mul gY.val).shade hs).and
        (eventually_gt_atTop 0)).exists
      exact ⟨a,hpos,P,hP,arr,hg⟩
    · obtain ⟨P,hP,gP,hw,arr⟩ := hd
      refine ⟨1,one_pos,P,hP,arr,?_⟩
      rw [shade, one_smul]
      exact d.turn_sub _ _ gP hw
  obtain ⟨a,hpos,P,hP,arr,hg⟩ := this
  refine ⟨a,hpos,P,hP,.strict hg ?_⟩
  intro i j hij
  rw [← d.turn_smul, twist_turn, d.turn_apply]
  have zero := arr (i := i) (j := j) hij
  unfold Frame.Twist at zero ⊢
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, zero,
    smul_zero, mul_zero, zero_mul]

lemma section_scaled (m : Mode) (hs : IntermediateScale K S) (d : WeightScale K)
    {M : Matrix J I (UltraGerm u ℤ)} (h : X.Surj K S Y M) :
    ∃ a > (0 : ℝ), ∃ Q : Matrix I J (UltraGerm u ℂ),
      d.turn X.wt Y.wt (M.map (glow u)) * Q = m.shade S a • (1 : Matrix J J (UltraGerm u ℂ)) ∧
      m.Arrow K S (m.scaled d Y) (m.scaled d X) Q := by
  obtain ⟨a,hpos,P,hP,hQ⟩ := section_aux (X := X) (Y := Y) m hs d
    (fun P => M.map (glow u) * P = 1) h.act_split h.dorm_split
  exact ⟨a,hpos,_,by rw [Matrix.mul_smul, ← WeightScale.turn_mul, hP, WeightScale.turn_one],hQ⟩

lemma retract_scaled (m : Mode) (hs : IntermediateScale K S) (d : WeightScale K)
    {M : Matrix J I (UltraGerm u ℤ)} (h : X.Inj K S Y M) :
    ∃ a > (0 : ℝ), ∃ Q : Matrix I J (UltraGerm u ℂ),
      Q * d.turn X.wt Y.wt (M.map (glow u)) = m.shade S a • (1 : Matrix I I (UltraGerm u ℂ)) ∧
      m.Arrow K S (m.scaled d Y) (m.scaled d X) Q := by
  obtain ⟨a,hpos,P,hP,hQ⟩ := section_aux (X := X) (Y := Y) m hs d
    (fun P => P * M.map (glow u) = 1) h.act_split h.dorm_split
  exact ⟨a,hpos,_,by rw [Matrix.smul_mul, ← WeightScale.turn_mul, hP, WeightScale.turn_one],hQ⟩

end Mode

end OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Disc
section

/-!
# Horizontal discs of moving flags

A pair of horizontal discs of automorphisms presents a family of active and dormant flags up
to changes of adapted bases. The active change of basis may grow at the specialization scale.
The dormant change of basis satisfies subpower bounds in weight coordinates.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

open Filter Specialization Matrix

open Topology Metric
open scoped Matrix.Norms.Operator

/-- Disk-index sequences. -/
abbrev DiscPoints (ι : Type*) := ι → closedBall (0 : ℂ) 1

def still (ι : Type*) : DiscPoints ι := fun _ => ⟨0, mem_closedBall_self zero_le_one⟩

variable {ι : Type*}

structure HorizontalDisc (u : Ultrafilter ι) (I : Type*) [Fintype I] [DecidableEq I] where
  degree : I → ℕ
  spin : ι → ℂ → GL I ℂ
  tiny : Interpolation.ShrinkingDisk u (fun j => (degree j : ℤ)) (fun i z => (spin i z).val)

variable {u : Ultrafilter ι} {I : Type*} [Fintype I] [DecidableEq I]
variable {K S : LogScale u}

namespace HorizontalDisc

variable (b : HorizontalDisc u I)

/-- Evaluate at a moving point of the disk. -/
def see (z : DiscPoints ι) : GL I (UltraGerm u ℂ) :=
  linearGerm u (fun i => b.spin i (z i))

lemma see_val (z : DiscPoints ι) :
    (b.see z).val = matrixGerm u (fun i => (b.spin i (z i)).val) := rfl

lemma guard (r : LogScale u) (z : DiscPoints ι) : r.Guard .sub (b.see z) := by
  have aux {a : ι → Matrix I I ℂ} (h : Tendsto a u (𝓝 1)) :
      r.All .sub (matrixGerm u a) := by
    intro i j
    have ht : Tendsto (fun k => a k i j) u (𝓝 ((1 : Matrix I I ℂ) i j)) :=
      (continuous_apply_apply _ _).continuousAt.tendsto.comp h
    exact r.sub_of_bounded _ (ht.norm.eventually (ge_mem_nhds (lt_add_one _)))
  refine ⟨aux (b.tiny.tendsto z), aux ?_⟩
  simpa only [← Matrix.coe_units_inv] using b.tiny.tendsto_inv z

lemma tiny_one (e : I → ℕ) :
    Interpolation.ShrinkingDisk (u : Filter ι) (fun j => (e j : ℤ))
      (fun (_ : ι) (_ : ℂ) => (1 : Matrix I I ℂ)) where
  horiz := .of_forall fun _ => {
    hol := analyticOnNhd_const
    step := fun z _ => by
      erw [deriv_const z (1 : Matrix I I ℂ), Matrix.mul_zero]
      exact ShiftHomog.zero
  }
  small ε h := .of_forall fun _ z _ => by
    rw [sub_self, norm_zero]
    exact h.le

/-- No motion. -/
def calm (u : Ultrafilter ι) (e : I → ℕ) : HorizontalDisc u I where
  degree := e
  spin _ _ := 1
  tiny := tiny_one _

lemma see_calm (e : I → ℕ) (z : DiscPoints ι) : (calm u e).see z = 1 :=
  map_one (linearGerm _)

/-- The move in basis C is compatible with these frames. -/
structure Align (C : GL I (UltraGerm u ℂ)) (F : DiscPoints ι → Frame I (UltraGerm u ℂ)) : Prop where
  degree : ∀ z, (F z).degree = b.degree
  coor : ∀ z, PreservesFlag b.degree b.degree ((F z).coor * (C * b.see z).val)

end HorizontalDisc

/-- A disk family of profiles varying by horizontal motions. -/
structure Interpolable (d : WeightScale K) (S : LogScale u) (N : ℕ) (X : DiscPoints ι → Profile u I) : Prop where
  tame : ∀ z, (X z).ScaledTame d S N
  wt : ∀ z z', (X z).wt = (X z').wt
  act : ∃ (b : HorizontalDisc u I) (C : GL I (UltraGerm u ℂ)), S.Guard .mild C ∧
    b.Align C (fun z => (X z).act)
  dorm : ∃ (b : HorizontalDisc u I) (C : GL I (UltraGerm u ℂ)),
    (∀ z, K.log.Guard .sub ((d.D (X z).wt)⁻¹ * C)) ∧
    b.Align C (fun z => (X z).dorm)

variable {d : WeightScale K} {N : ℕ} {X : DiscPoints ι → Profile u I}

lemma Interpolable.swing (h : Interpolable d S N X) (e : WeightScale K) : Interpolable e S N X where
  tame z := (h.tame z).swing e
  wt := h.wt
  act := h.act
  dorm := by
    obtain ⟨b,C,hC,hb⟩ := h.dorm
    refine ⟨b,C,fun z => ?_,hb⟩
    simpa only [mul_assoc, mul_inv_cancel_left] using
      (e.cmp_D d (X z).wt).mul (hC z)

lemma WeightScale.keeps (d : WeightScale K) (w e : I → ℕ) :
    PreservesFlag e e (d.D w).val := by
  intro i j hij
  have h : i ≠ j := by
    rintro rfl
    beta_reduce at hij
    omega
  rw [WeightScale.D, beam_val, diagonal_apply_ne _ h]

lemma Interpolable.stationaryDorm
    (ht : ∀ z, (X z).ScaledTame d S N)
    (hw : ∀ z z', (X z).wt = (X z').wt)
    (hd : ∀ z z', (X z).dorm = (X z').dorm)
    (b : HorizontalDisc u I) (C : GL I (UltraGerm u ℂ)) (hC : S.Guard .mild C)
    (ha : b.Align C (fun z => (X z).act)) :
    Interpolable d S N X where
  tame := ht
  wt := hw
  act := ⟨b,C,hC,ha⟩
  dorm := by
    let z₀ := still ι
    refine ⟨HorizontalDisc.calm u (X z₀).dorm.degree, (X z₀).dorm.basis * d.D (X z₀).wt,
      fun z => ?_,⟨fun z => ?_,fun z => ?_⟩⟩
    · rw [hw z z₀, ← mul_assoc]
      exact (ht z₀).dorm
    · rw [hd z z₀]
      rfl
    · rw [hd z z₀, HorizontalDisc.see_calm, mul_one, Units.val_mul, ← Matrix.mul_assoc]
      rw [show (X z₀).dorm.coor * (X z₀).dorm.basis.val = 1 from Units.inv_mul _,
        Matrix.one_mul]
      exact d.keeps _ _

/-- Special case of profiles, two coincident frames with degree equal to weight. -/
def paired (w : I → ℕ) (g : GL I (UltraGerm u ℂ)) : Profile u I where
  wt := w
  act := ⟨w,g⟩
  dorm := ⟨w,g⟩

lemma paired_degreeSum (w : I → ℕ) (g : GL I (UltraGerm u ℂ)) (a : ℕ → ℝ) :
    (paired w g).degreeSum a = 0 := by
  simp [Profile.degreeSum, paired]

lemma paired_tame (hs : IntermediateScale K S) {w : I → ℕ} {g : GL I (UltraGerm u ℂ)}
    (hw : ∀ i, w i ≤ N) (h : K.log.Guard .sub (d.dress w g)) :
    (paired w g).ScaledTame d S N :=
  ⟨hw, hw, hw, ((d.mild_of_dress _ h).stepUp hs.lower).toMild, h⟩

/-- Paired interpolation criterion in scaled coordinates. -/
lemma Interpolable.paired (hs : IntermediateScale K S) (w : I → ℕ) (hw : ∀ i, w i ≤ N)
    (g : DiscPoints ι → GL I (UltraGerm u ℂ))
    (b : HorizontalDisc u I) (hb : b.degree = w)
    (a : GL I (UltraGerm u ℂ)) (ha : K.log.Guard .sub a)
    (h : ∀ z, d.dress w (g z) = a * b.see z) :
    Interpolable d S N (fun z => paired w (g z)) := by
  let C := d.D w * a
  have hC : S.Guard .mild C :=
    (((d.mild_D _).mul ha.toMild).stepUp hs.lower).toMild
  have hA : b.Align C (fun z => (MovingFlags.paired w (g z)).act) := by
    refine ⟨fun z => hb.symm,fun z => ?_⟩
    have hc : C * b.see z = g z * d.D w := by
      unfold C
      rw [mul_assoc, ← h, WeightScale.dress, ← mul_assoc, mul_inv_cancel_left]
    change PreservesFlag _ _ ((g z)⁻¹.val * _)
    rw [hc, Units.val_mul, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    exact d.keeps _ _
  refine ⟨fun z => ?_, fun _ _ => rfl, ⟨b,C,hC,hA⟩,⟨b,C,fun z => ?_, hA⟩⟩
  · exact paired_tame hs hw (by rw [h]; exact ha.mul (b.guard _ _))
  · change K.log.Guard .sub ((d.D w)⁻¹ * C)
    rwa [show (d.D w)⁻¹ * C = a from inv_mul_cancel_left _ _]

lemma IntermediateScale.poly {a : GL I (UltraGerm u ℂ)}
    (h : IntermediateScale K S) (ha : K.log.Guard .mild a) :
    K.Guard .sub a :=
  (ha.stepUp h.lower).toMild.stepUp h.upper

variable {w : I → ℕ} {g h : GL I (UltraGerm u ℂ)} {M : Matrix I I (UltraGerm u ℤ)}

lemma paired_arrow (hs : IntermediateScale K S)
    (hg : K.log.Guard .sub (d.dress w g))
    (hh : K.log.Guard .sub (d.dress w h))
    (herr : K.All .tiny (M.map (glow u) * g.val - h.val)) :
    (paired w g).ScaledArrow d S (paired w h) M := by
  have ht := (hs.poly (d.mild_of_dress _ hh)).rev.toMild.mul_tiny herr
  rw [Matrix.mul_sub, Units.inv_mul, ← Matrix.mul_assoc] at ht
  have ha (i j : I) (hij : w j < w i) :
      K.Tiny ((h⁻¹.val * M.map (glow u) * g.val) i j) := by
    have ne : i ≠ j := fun he => (ne_of_gt hij) (congrArg w he)
    simpa only [Matrix.sub_apply, Matrix.one_apply_ne ne, sub_zero] using ht i j
  refine ⟨?_,ha,fun i j hij => (((ha i j hij).toLow).stepDn hs.upper).toLow⟩
  have hp := (hs.poly (d.mild_D w)).toMild
  have h₀ : K.All .tiny (d.turn w w (M.map (glow u) * g.val - h.val)) :=
    (hp.rev.mul_tiny herr).tiny_mul hp.val
  have h₁ : K.log.All .sub (d.turn w w (M.map (glow u) * g.val - h.val)) :=
    fun i j => (((h₀ i j).toLow.stepDn hs.upper).toLow.stepDn hs.lower).toLow.toSub
  have h₂ : K.log.All .sub (d.turn w w (M.map (glow u) * g.val)) := by
    rw [← sub_add_cancel (M.map (glow u) * g.val) h.val, WeightScale.turn_add]
    exact h₁.add hh.val
  rw [d.turn_mul w w w, ← d.dress_val] at h₂
  have := h₂.mul hg.rev
  rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at this
  exact this

end OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Measurement
section

/-!
# Measurements of framed filtrations

Each complex coordinate contributes two real components to the length formula. An integral
matrix acts on labels by its transpose, so a strict quotient induces an image and a strict
inclusion induces a preimage. The measurement also respects horizontal discs. See §§L2–4 and
L6 of the Schanuel manuscript.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

open Filter Matrix Growth WeightCut
open scoped Alphabet

variable [StateSpace.Facts] {ι : Type}

/-- Width for measurements. -/
abbrev screen {u : Ultrafilter ι} (K : LogScale u) (R : ℕ) : ι → ℕ :=
  fun i => WeightCut.band R (K.height i)

/-- Measurements of bounded profiles.
`K` is physical scale, `S` log-specialization scale.
`N` is the maximum degree or weight in profiles.
`R` is the finite measurement radius parameter.
`η` is a lower bound on active lengths per degree step. -/
structure Measurement (B : ScaledFamily ι) (K S : LogScale B.U) (N R : ℕ) (η : ℝ) where
  midscale : IntermediateScale K S
  a : ℕ → ℝ
  a_zero : a 0 = 0
  inc : ∀ j < N, a (j+1) - a j ∈ Set.Icc η 1
  x {I : Type} [Fintype I] [DecidableEq I] :
    Profile B.U I → Register B (screen K R) I
  bandDial {I : Type} [Fintype I] [DecidableEq I]
    {d : WeightScale K} {X : Profile B.U I} (hX : X.ScaledTame d S N) : (x X).Band 0 1
  lengthDial {I : Type} [Fintype I] [DecidableEq I]
    {d : WeightScale K} {X : Profile B.U I} (hX : X.ScaledTame d S N) :
    (x X).length = algebraMap ℝ _ (2 * ((R : ℝ) * Fintype.card I + X.degreeSum a))
  lamp (I : Type) [Fintype I] [DecidableEq I] :
    x (paired (fun _ : I => 0) 1) =
      Register.step B (screen K R) I (fun i => radius R (K.height i))
  arrowDial {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {d : WeightScale K} {X : Profile B.U I} {Y : Profile B.U J}
    (hX : X.ScaledTame d S N) (hY : Y.ScaledTame d S N)
    {M : ι → Matrix J I ℤ} (h : X.ScaledArrow d S Y (matrixGerm B.U M)) :
    LimitState.Map (fun i => ComplexDigits.iAct _ (M i)ᵀ) (x Y) (x X)
  backDial {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {d : WeightScale K} {X : Profile B.U I} {Y : Profile B.U J}
    (hX : X.ScaledTame d S N) (hY : Y.ScaledTame d S N)
    {M : ι → Matrix J I ℤ} (h : X.Surj K S Y (matrixGerm B.U M)) :
    LimitState.back (fun i => ComplexDigits.iAct _ (M i)ᵀ) 0 (x X) = x Y
  forwardDial {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {d : WeightScale K} {X : Profile B.U I} {Y : Profile B.U J}
    (hX : X.ScaledTame d S N) (hY : Y.ScaledTame d S N)
    {M : ι → Matrix J I ℤ} (h : X.Inj K S Y (matrixGerm B.U M)) :
    LimitState.forward (fun i => ComplexDigits.iAct _ (M i)ᵀ) 1 (x Y) = x X
  disc {I : Type} [Fintype I] [DecidableEq I]
    {d : WeightScale K} {X : DiscPoints ι → Profile B.U I} (h : Interpolable d S N X) :
    Disc (fun z => x (X z))

namespace Measurement

variable {B : ScaledFamily ι} {K S : LogScale B.U} {N R : ℕ} {η : ℝ}
  (F : Measurement B K S N R η)
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {X : Profile B.U I} {Y : Profile B.U J}

lemma band (hX : X.Tame K S N) :
    (F.x X).Band 0 1 :=
  F.bandDial (hX.dial K.dial)

lemma length (hX : X.Tame K S N) :
    (F.x X).length = algebraMap ℝ _ (2 * ((R : ℝ) * Fintype.card I + X.degreeSum F.a)) :=
  F.lengthDial (hX.dial K.dial)

variable {M : ι → Matrix J I ℤ}

lemma arrow (hX : X.Tame K S N) (hY : Y.Tame K S N)
    (h : X.Arrow K S Y (matrixGerm B.U M)) :
    LimitState.Map (fun i => ComplexDigits.iAct _ (M i)ᵀ) (F.x Y) (F.x X) :=
  F.arrowDial (hX.dial K.dial) (hY.dial _) (h.dial _)

lemma back (hX : X.Tame K S N) (hY : Y.Tame K S N)
    (h : X.Surj K S Y (matrixGerm B.U M)) :
    LimitState.back (fun i => ComplexDigits.iAct _ (M i)ᵀ) 0 (F.x X) = F.x Y :=
  F.backDial (hX.dial K.dial) (hY.dial _) h

lemma forward (hX : X.Tame K S N) (hY : Y.Tame K S N)
    (h : X.Inj K S Y (matrixGerm B.U M)) :
    LimitState.forward (fun i => ComplexDigits.iAct _ (M i)ᵀ) 1 (F.x Y) = F.x X :=
  F.forwardDial (hX.dial K.dial) (hY.dial _) h

variable {Y : Profile B.U I}

lemma leDial {d : WeightScale K} (hX : X.ScaledTame d S N) (hY : Y.ScaledTame d S N)
    (h : X.ScaledArrow d S Y 1) : F.x X ≤ F.x Y := by
  have h' := F.arrowDial (M := fun _ => 1) hX hY (by rw [matrixGerm_one]; exact h)
  exact LimitState.le_of_map_id (h'.congr fun _ _ => by rw [transpose_one, ComplexDigits.iAct_one]; rfl)

lemma le (hX : X.Tame K S N) (hY : Y.Tame K S N)
    (h : X.Arrow K S Y 1) : F.x X ≤ F.x Y :=
  F.leDial (hX.dial K.dial) (hY.dial _) (h.dial _)

lemma stable (hX : X.Tame K S N) (hY : Y.Tame K S N)
    (hw : X.wt = Y.wt) (ha : X.act.degree = Y.act.degree)
    (hd : X.dorm.degree = Y.dorm.degree)
    (ha' : K.All .tiny (X.act.mat - Y.act.mat)) (hd' : S.All .low (X.dorm.mat - Y.dorm.mat)) :
    F.x X = F.x Y := by
  have h := F.le hX hY (Profile.Arrow.of_near F.midscale hY hw ha hd ha' hd')
  refine LimitState.eq_of_length_le h (le_of_eq ?_)
  rw [F.length hX, F.length hY]
  unfold Profile.degreeSum
  rw [hw, ha, hd]

end Measurement

end OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

end
end
end
