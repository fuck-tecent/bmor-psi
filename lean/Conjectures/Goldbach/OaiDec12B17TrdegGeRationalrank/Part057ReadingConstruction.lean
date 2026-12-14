import Conjectures.Goldbach.OaiDec12B19Schanuel.Part006QuasiAdditivePi
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part067Packing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.SetTheory.Cardinal.Finite
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part010RadixEnumeration
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part042MeasurementScales

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.ApproximateEquivalence
section

/-!
# Equivalences from approximate sections

A matching gives an equivalence between equally sized finite abelian groups. It is near
the forward map when that map is approximately additive and the backward map is a near
section. The construction uses the matching theorem in Schanuel.MomentPacking.Matching.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

open OAI.NumberTheory.Transcendence.Schanuel
open OAI.Analysis

section

variable {X Y : Type} [Finite X] [Finite Y] [AddCommGroup X] [AddCommGroup Y]
variable (h : Nat.card X = Nat.card Y) (f : X → Y) (g : Y → X)

include h in
private lemma matching :
    ∃ e : X ≃ Y, ∃ c : X → Y, ∀ x, e x = f (x - g (c x)) + c x := by
  obtain ⟨t⟩ := Finite.card_eq.mp h
  let p : X × Y ≃ Y × X :=
    { toFun := fun (x,y) ↦ (f (x - g y) + y, x - g y)
      invFun := fun (z,w) ↦ (w + g (-f w + z), -f w + z)
      left_inv := by intro (x,y); simp
      right_inv := by intro (z,w); simp }
  obtain ⟨e, c, he⟩ := MomentPacking.exists_matching_perm (p.trans (t.symm.prodCongr t))
  exact ⟨e.trans t, c, fun x ↦ t.eq_symm_apply.mp (he x)⟩

/-- Straighten f to an equivalence, using g as an approximate section. -/
def straighten : X ≃ Y :=
  (matching h f g).choose

end

variable {ι : Type} {s : Scale ι}
variable {X Y : ι → Type} [∀ i, Finite (X i)] [∀ i, Finite (Y i)]
  [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
variable (h : ∀ i, Nat.card (X i) = Nat.card (Y i))
variable {f : ∀ i, X i → Y i} {g : ∀ i, Y i → X i}
variable (hf : s.QuasiAdditive f) (hg : s.Near (fun i y ↦ f i (g i y)) (fun _ y ↦ y))

include hf hg

lemma near_straighten :
    s.Near (fun i x ↦ straighten (h i) (f i) (g i) x) f := by
  choose c hc using fun i ↦ (matching (h i) (f i) (g i)).choose_spec
  let w (i : ι) (x : X i) := x - g i (c i x)
  have hz := hf.map_add w (fun i x ↦ g i (c i x))
  simp only [w, sub_add_cancel] at hz
  exact (hz.trans (((Scale.Near.refl (fun i x ↦ f i (w i x))).add
    (hg.comp_right c)).congr_right (fun i x ↦ (hc i x).symm))).symm

lemma quasi_straighten :
    s.QuasiAdditive (fun i x ↦ straighten (h i) (f i) (g i) x) :=
  (near_straighten h hf hg).symm.quasi hf

lemma near_straighten_symm :
    s.Near (fun i y ↦ (straighten (h i) (f i) (g i)).symm y) g :=
  ((quasi_straighten h hf hg).symm.map_near
    (((near_straighten h hf hg).comp_right g).trans hg).symm).congr_right
      (fun _ _ ↦ Equiv.symm_apply_apply ..)

end OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

end
end

-- OAI.LinearAlgebra.SmithCoordinates
section

/-!
# Smith coordinates for modular submodules

Reduce an integer lattice to Smith normal form to express its image in the modular

-/

noncomputable section
namespace OAI.LinearAlgebra

open Matrix Module
open OAI.NumberTheory (ModulusFactorization rescaleZMod)

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A basis with cutoffs. -/
structure SmithCoordinates (n : ℕ) (I : Type) [Fintype I] [DecidableEq I] where
  basis : GL I (ZMod n)
  cut : I → ModulusFactorization n

namespace SmithCoordinates

variable {n : ℕ} (d : SmithCoordinates n I)

/-- Generator: diagonal followed by change of basis. -/
def gen : Matrix I I (ZMod n) :=
  d.basis.val * diagonal (fun j ↦ ((d.cut j).b : ZMod n))

variable [NeZero n]

lemma card_range : Nat.card (LinearMap.range d.gen.mulVecLin) = ∏ j, (d.cut j).a := by
  let g : (∀ j, ZMod (d.cut j).a) → (I → ZMod n) :=
    fun x ↦ d.basis.val *ᵥ (fun j ↦ rescaleZMod n (x j))
  have gm (x : I → ZMod n) : g (fun j ↦ (d.cut j).residue (x j)) = d.gen.mulVecLin x := by
    rw [gen, mulVecLin_apply, ← mulVec_mulVec]
    unfold g
    congr 1
    funext j
    rw [OAI.NumberTheory.ModulusFactorization.up_residue, mulVec_diagonal]
  have gi : Function.Injective g := by
    intro x y h
    have := congrArg (d.basis⁻¹.val *ᵥ ·) h
    simp only [g, mulVec_mulVec, Units.inv_mul, one_mulVec] at this
    exact funext fun j ↦ (d.cut j).injective_up (congrFun this j)
  have im : Set.range g = ↑(LinearMap.range d.gen.mulVecLin) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      choose z hz using fun j ↦ (d.cut j).surjective_residue (y j)
      exact ⟨z, (gm z).symm.trans (congrArg g (funext hz))⟩
    · rintro ⟨y, rfl⟩
      exact ⟨_, gm y⟩
  rw [← SetLike.coe_sort_coe, ← im, Nat.card_range_of_injective gi,
    Nat.card_pi]
  simp

private lemma integral (P : Submodule ℤ (I → ℤ)) (hp : ∀ x, (n : ℤ) • x ∈ P) :
    ∃ G : GL I ℤ, ∃ f : I → ModulusFactorization n, ∀ x,
      x ∈ P ↔ ∃ y : I → ℤ, x = G.val *ᵥ (fun j ↦ (f j).b * y j) := by
  let k : (I → ℤ) →ₗ[ℤ] P :=
    ((n : ℤ) • LinearMap.id).codRestrict P hp
  have hi : Function.Injective k := by
    intro x y h
    have h' : (n : ℤ) • x = (n : ℤ) • y := congrArg Subtype.val h
    funext j
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne _)) (congrFun h' j)
  obtain ⟨b, c, d, hd⟩ := Submodule.exists_smith_normal_form_of_rank_eq (Pi.basisFun ℤ I)
    (P.finrank_le.antisymm (LinearMap.finrank_le_finrank_of_injective hi))
  let e := b.equivFun.symm
  have he (y : I → ℤ) :
      (d.equivFun.symm y : I → ℤ) = e (fun j ↦ c j * y j) := by
    rw [Basis.equivFun_symm_apply, Submodule.coe_sum]
    unfold e
    rw [Basis.equivFun_symm_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Submodule.coe_smul_of_tower, hd, ← mul_smul, mul_comm]
  have mem (x : I → ℤ) : x ∈ P ↔ ∃ y : I → ℤ, x = e (fun j ↦ c j * y j) := by
    constructor
    · intro hx
      exact ⟨d.equivFun ⟨x,hx⟩, by rw [← he, LinearEquiv.symm_apply_apply]⟩
    · rintro ⟨y, rfl⟩
      rw [← he]
      exact Subtype.property _
  have hc (j : I) : (c j).natAbs ∣ n := by
    obtain ⟨y, hy⟩ := (mem _).mp (hp (e (fun _ ↦ 1)))
    rw [← map_smul] at hy
    have := congrFun (e.injective hy) j
    rw [Pi.smul_apply, smul_eq_mul, mul_one] at this
    simpa using Int.natAbs_dvd_natAbs.mpr (show c j ∣ n from ⟨_, this⟩)
  let f (j) : ModulusFactorization n :=
    ⟨n / (c j).natAbs, _, Nat.div_mul_cancel (hc j)⟩
  let G := GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv e)
  have g (x) : G.val *ᵥ x = e x :=
    LinearMap.toMatrix'_mulVec e.toLinearMap x
  refine ⟨G, f, fun x ↦ ?_⟩
  simp only [mem, g, f]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨fun j ↦ (c j).sign * y j, ?_⟩
    congr 1
    funext j
    rw [← mul_assoc, mul_comm _ (Int.sign _), Int.natCast_natAbs, Int.sign_mul_abs]
  · rintro ⟨y, rfl⟩
    refine ⟨fun j ↦ (c j).sign * y j, ?_⟩
    congr 1
    funext j
    rw [← mul_assoc, mul_comm _ (Int.sign _), Int.sign_mul_self]

lemma exists_gen (P : Submodule (ZMod n) (I → ZMod n)) :
    ∃ d : SmithCoordinates n I, LinearMap.range d.gen.mulVecLin = P := by
  let p := Int.castRingHom (ZMod n)
  let q : (I → ℤ) →ₗ[ℤ] (I → ZMod n) :=
    AddMonoidHom.toIntLinearMap
      (AddMonoidHom.mk' (fun x j ↦ p (x j)) (fun _ _ ↦ funext fun _ ↦ map_add ..))
  have qsur : Function.Surjective q := fun x ↦
    ⟨fun j ↦ (x j).val, funext fun j ↦ by
      change p ((x j).val : ℤ) = x j
      simp⟩
  let S := Submodule.comap q (P.restrictScalars ℤ)
  have hs (x) : (n : ℤ) • x ∈ S := by
    suffices q ((n : ℤ) • x) = 0 from
      Submodule.mem_comap.mpr (by rw [this]; exact Submodule.zero_mem _)
    funext j
    change p ((n : ℤ) * x j) = 0
    simp
  obtain ⟨G, f, m⟩ := integral S hs
  let d : SmithCoordinates n I := ⟨GeneralLinearGroup.map p G, f⟩
  have key (y : I → ℤ) :
      q (G.val *ᵥ (fun j ↦ (f j).b * y j)) = d.gen.mulVecLin (q y) := by
    rw [gen, mulVecLin_apply, ← mulVec_mulVec]
    have em (z) : q (G.val *ᵥ z) = d.basis.val *ᵥ q z :=
      funext (p.map_mulVec G.val z)
    rw [em]
    congr 1
    funext j
    rw [mulVec_diagonal]
    change p ((f j).b * y j) = _
    rw [map_mul, map_natCast]
    rfl
  refine ⟨d, le_antisymm ?_ ?_⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨y, rfl⟩ := qsur y
    rw [← key]
    exact (m _).mpr ⟨y, rfl⟩
  · intro z hz
    obtain ⟨z, rfl⟩ := qsur z
    obtain ⟨y, rfl⟩ := (m _).mp hz
    exact ⟨_, (key y).symm⟩

end SmithCoordinates
end OAI.LinearAlgebra

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.EquivariantEncoding
section

/-!
# Equivariant encoding by cyclic addresses

Partition the address interval into blocks indexed by the radix enumeration. Within each
block, the modular general linear group acts contravariantly on the encoded labels, and
the coordinate functions satisfy exact equivariance.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

open OAI.NumberTheory (RadixEnumeration)

open OAI.NumberTheory.Transcendence.Schanuel
open OAI.Analysis Matrix Filter Topology

abbrev lampSize (b : ℕ) (I : Type) := 2 ^ (b * (2 * Nat.card I))

/-- A lamp ledger: tiling according to a tariff. Coordinates (slots
doubled) indexed by I ⊕ I. -/
structure Ledger (L b : ℕ) (I : Type) [Fintype I] where
  tariff : RadixEnumeration (L ^ depth L b) (I ⊕ I)
  count : ℕ
  sizes : Fin count → ℕ
  blocks (i) : tariff.Block (sizes i)
  sum : ∑ i, sizes i = lampSize b I

namespace Ledger

variable {L b : ℕ} {I : Type}

def coords : Label L b I ≃+ (I ⊕ I → R L b) where
  toFun x := Sum.elim (fun i ↦ (x i).1) (fun i ↦ (x i).2)
  invFun y i := (y (.inl i), y (.inr i))
  left_inv _ := rfl
  right_inv _ := funext fun | .inl _ => rfl | .inr _ => rfl
  map_add' _ _ := funext fun | .inl _ => rfl | .inr _ => rfl

variable [Fintype I] (d : Ledger L b I)

def price (x : Label L b I) : ℕ :=
  d.tariff.price (coords x)

def bill (x : Label L b I) : Lamp b I := d.price x

lemma safe (i : Fin d.count) {x} (h : d.price x < d.sizes i)
    (M : Matrix I I (R L b)) : d.price (labelMap M x) < d.sizes i := by
  obtain ⟨r, hr⟩ := (d.blocks i).2
  rw [price, hr, ← map_nsmul, EmbeddingLike.map_eq_zero_iff] at h ⊢
  rw [← map_nsmul, h, map_zero]

abbrev Loc := Σ i : Fin d.count, Fin (d.sizes i)

def start (i : Fin d.count) : Lamp b I :=
  ↑(∑ j : Fin i.val, d.sizes (Fin.castLE i.isLt.le j))

def number : d.Loc ≃ Lamp b I :=
  (finSigmaFinEquiv.trans (finCongr d.sum)).trans
    { toFun := fun i ↦ i.val
      invFun := fun x ↦ ⟨x.val, x.val_lt⟩
      left_inv := fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := fun x ↦ x.natCast_zmod_val }

lemma number_eq (p : d.Loc) : d.number p = d.start p.1 + p.2.val := by
  change ((finSigmaFinEquiv p).val : Lamp b I) = _
  rw [finSigmaFinEquiv_apply, Nat.cast_add, start]

def tag (y : Lamp b I) : Fin d.count :=
  (d.number.symm y).1

lemma exists_code (y : Lamp b I) : ∃ x, d.price x = (d.number.symm y).2.val := by
  obtain ⟨v, -, h⟩ := d.tariff.bij.surjOn
    ((d.number.symm y).2.isLt.trans_le (d.blocks _).1)
  exact ⟨coords.symm v, by rw [price, AddEquiv.apply_symm_apply, h]⟩

def code (y : Lamp b I) : Label L b I := (d.exists_code y).choose

lemma price_code (y : Lamp b I) : d.price (d.code y) = (d.number.symm y).2.val :=
  (d.exists_code y).choose_spec

lemma balance (y : Lamp b I) : d.start (d.tag y) + d.bill (d.code y) = y := by
  rw [bill, d.price_code, tag, ← d.number_eq, Equiv.apply_symm_apply]

lemma unique {y z} (ht : d.tag y = d.tag z) (hx : d.code y = d.code z) : y = z :=
  (d.balance y).symm.trans (by rw [ht, hx, d.balance])

def turn (M : Matrix I I (R L b)) (y : Lamp b I) : Lamp b I :=
  d.number ⟨d.tag y, ⟨_, d.safe (d.tag y)
    (x := d.code y) (by rw [d.price_code]; exact Fin.isLt _) M⟩⟩

lemma tag_turn (M) (y) : d.tag (d.turn M y) = d.tag y := by
  rw [turn, tag, Equiv.symm_apply_apply]

lemma code_turn (M) (y) : d.code (d.turn M y) = labelMap M (d.code y) := by
  apply coords.injective
  apply d.tariff.injective
  rw [← price, d.price_code, turn, Equiv.symm_apply_apply]
  rfl

lemma turn_mul (M N : Matrix I I (R L b)) (y) :
    d.turn (M*N) y = d.turn N (d.turn M y) :=
  d.unique (by rw [d.tag_turn, d.tag_turn, d.tag_turn])
    (by rw [d.code_turn, d.code_turn, d.code_turn, labelMap_mul])

variable [DecidableEq I]

lemma turn_one (y) : d.turn 1 y = y :=
  d.unique (d.tag_turn 1 y) (by rw [d.code_turn, labelMap_one])

/-- Lamp representation. -/
def rotor : GL I (R L b) →* Equiv.Perm (Lamp b I) where
  toFun g :=
    { toFun := d.turn g⁻¹.val
      invFun := d.turn g.val
      left_inv := fun y ↦ by rw [← d.turn_mul, Units.inv_mul, d.turn_one]
      right_inv := fun y ↦ by rw [← d.turn_mul, Units.mul_inv, d.turn_one] }
  map_one' := Equiv.ext d.turn_one
  map_mul' g h := Equiv.ext fun y ↦ by
    change d.turn (g*h)⁻¹.val y = _
    rw [show (g*h)⁻¹ = h⁻¹*g⁻¹ from by group, Units.val_mul, d.turn_mul]; rfl

def share (j : I) (p : Fin d.count) : Lamp b I :=
  if j = Classical.choice (show Nonempty I from ⟨j⟩) then d.start p else 0

lemma sum_share (p : Fin d.count) : ∑ j, d.share j p = d.start p := by
  cases isEmpty_or_nonempty I with
  | inl h =>
    have : Subsingleton (Lamp b I) := by
      rw [Lamp, Nat.card_of_isEmpty, mul_zero, mul_zero, Bits, pow_zero]
      infer_instance
    exact Subsingleton.elim ..
  | inr h =>
    change (∑ j, if j = Classical.choice h then d.start p else 0) = _
    simp

def payment (j : I) (v : Wire L b I) (y : Lamp b I) : Lamp b I :=
  d.share j (d.tag y) + d.bill (labelMap (vecMulVec v (Pi.single j 1)) (d.code y))

lemma twist (j) (v) (g : GL I (R L b)) (y) :
    d.payment j v (d.rotor g y) = d.payment j (g⁻¹.val *ᵥ v) y := by
  change d.payment j v (d.turn g⁻¹.val y) = _
  rw [payment, payment, tag_turn, code_turn, ← labelMap_mul, mul_vecMulVec]

private lemma diag_col (j : I) (x : Label L b I) (k : I) :
    labelMap (vecMulVec (Pi.single j 1) (Pi.single j 1)) x k =
      if k = j then x k else 0 := by
  rw [labelMap_apply]
  by_cases h : k = j
  · subst k; simp [vecMulVec, Pi.single_apply]
  · simp [vecMulVec, h]

private lemma sum_price (x : Label L b I) :
    ∑ j, d.price (labelMap (vecMulVec (Pi.single j 1) (Pi.single j 1)) x) = d.price x := by
  have coord (i : I ⊕ I) (j : I) :
      coords (labelMap (vecMulVec (Pi.single j 1) (Pi.single j 1)) x) i =
      if Sum.elim id id i = j then coords x i else 0 := by
    rcases i with k | k
    · change (labelMap _ x k).1 = if k = j then (x k).1 else 0
      rw [diag_col]
      split <;> rfl
    · change (labelMap _ x k).2 = if k = j then (x k).2 else 0
      rw [diag_col]
      split <;> rfl
  simp only [price, d.tariff.price_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [coord, apply_ite (d.tariff.fee i), d.tariff.zero_fee]

lemma total (y : Lamp b I) :
    ∑ j, d.payment j (Pi.single j 1) y = y := by
  unfold payment bill
  rw [Finset.sum_add_distrib, sum_share, ← Nat.cast_sum, d.sum_price]
  exact d.balance y

variable (e : ComplexDigits b I ≃ Lamp b I)

def device : MatrixPermutationModel L I b where
  lamp := e
  fly := e.symm.permCongrHom.toMonoidHom.comp d.rotor
  pay j v x := d.payment j v (e x)

lemma correct : (d.device e).Correct where
  total x := d.total (e x)
  twist j v g x := by
    change d.payment j v (e (e.symm (d.rotor g (e x)))) = _
    rw [e.apply_symm_apply, d.twist]; rfl

end Ledger
end OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.MatrixPermutationsProof
section

/-!
# Construction of the matrix permutations

Use the finite block encoding to build the exact action. A matching replaces the
approximate identification of binary labels with cyclic addresses by a bijection.
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels
noncomputable section
namespace DeviceProof

open OAI.NumberTheory.Transcendence.Schanuel
open OAI.Analysis Matrix Filter Topology

variable {ι I : Type} {L : ℕ}

def span (n : ℕ) : ℕ := n.sqrt + 1

lemma cheap {s : Scale ι} {b : ι → ℕ} (w : CompatibleRadixScale s b) (C : ℕ) :
    s.eval (fun i ↦ Real.log (↑(C ^ span (b i)))) = 0 := by
  have vanish : s.eval (fun i ↦ Real.sqrt (b i)) = 0 := by
    obtain ⟨t, ht⟩ := w.lim
    apply s.eval_eq_zero_iff.mpr
    have h := (w.null.mul ht).sqrt
    rw [zero_mul, Real.sqrt_zero] at h
    exact h.congr (fun i ↦ by rw [← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (s.nonneg _)])
  have vanish' : s.eval (fun i ↦ ((b i).sqrt : ℝ)) = 0 := by
    apply le_antisymm
    · rw [← vanish]
      exact s.eval_mono (.of_forall fun i ↦ Real.le_sqrt_of_sq_le
        (by rw [sq]; exact_mod_cast Nat.sqrt_le (b i)))
    · exact s.eval_nonneg (.of_forall fun _ ↦ Nat.cast_nonneg _)
  simp only [Nat.cast_pow, Real.log_pow, span, Nat.cast_add]
  rw [Scale.eval_mul_const, Scale.eval_add, vanish', eval_const w.null, add_zero]
  simp

variable [Fintype I]

structure Efficient {n : ℕ} (d : Ledger L n I) : Prop where
  carries : d.tariff.Light ((4 ^ Fintype.card (I ⊕ I)) ^ span n)
  count : d.count ≤ (2 * L ^ Fintype.card (I ⊕ I)) ^ span n

lemma existsEfficient (L n : ℕ) [Fact L.Prime] :
    ∃ d : Ledger L n I, Efficient d := by
  obtain ⟨t, ht, tiles⟩ :=
    OAI.NumberTheory.RadixEnumeration.plan (I ⊕ I) L (span n) (span n) (depth L n)
      ((depth_le L n).trans (Nat.lt_succ_sqrt n).le)
  obtain ⟨p, hp, s, sum, blocks⟩ := tiles (lampSize n I)
  refine ⟨⟨t, p, s, blocks, sum⟩, ⟨ht, hp.trans ?_⟩⟩
  let m := L ^ depth L n
  let r := Fintype.card (I ⊕ I)
  have le : lampSize n I / m ^ r ≤ L ^ r := by
    apply Nat.div_le_of_le_mul
    rw [lampSize, pow_mul, show 2 * Nat.card I = r by simp [r, two_mul, Nat.card_eq_fintype_card],
      ← mul_pow]
    exact Nat.pow_le_pow_left (lt_pow_depth_mul L n).le _
  rw [mul_pow]
  refine le_trans ?_
    (Nat.mul_le_mul_right ((L ^ r) ^ span n) (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := span n))))
  rw [Nat.succ_mul, add_comm]
  exact add_le_add le_rfl (le.trans (Nat.le_self_pow (by simp [span]) _))

section

variable {n : ℕ} (d : Ledger L n I)

/-- Ideal lamp coding. -/
def encode (x : ComplexDigits n I) : Lamp n I :=
  d.bill (toPrimePowerLabels L x)

def decode (y : Lamp n I) : ComplexDigits n I :=
  toBinaryLabels (d.code y)

/-- Actual lamp coding. -/
def lamp : ComplexDigits n I ≃ Lamp n I :=
  straighten (card_lamp n I).symm (encode d) (decode d)

end

section

variable {s : Scale ι} {b : ι → ℕ} (w : CompatibleRadixScale s b)
  (d : ∀ i, Ledger L (b i) I) (h : ∀ i, Efficient (d i))
include w h

lemma quasi_bill : s.QuasiAdditive (fun i ↦ (d i).bill) := by
  apply Scale.Thin.of_encard_bound _ (cheap w (4 ^ Fintype.card (I ⊕ I))).le
  refine .of_forall fun i ↦ ?_
  obtain ⟨c, hc, hcarries⟩ := (h i).carries
  refine (Set.encard_le_encard (t := Int.cast '' (c : Set ℤ)) ?_).trans
    ((Set.encard_image_le ..).trans (by simpa using (Nat.cast_le (α := ENat)).mpr hc))
  rintro _ ⟨⟨x,y⟩, rfl⟩
  refine ⟨_, hcarries (Ledger.coords x) (Ledger.coords y), ?_⟩
  simp [Ledger.bill, Ledger.price]

lemma tag : s.Thin (fun i ↦ (d i).tag) := by
  apply Scale.Thin.of_encard_bound _ (cheap w (2 * L ^ Fintype.card (I ⊕ I))).le
  refine .of_forall fun i ↦ (Set.encard_le_encard (Set.subset_univ _)).trans ?_
  simpa using (Nat.cast_le (α := ENat)).mpr (h i).count

lemma audit : s.Near (fun i y ↦ (d i).bill ((d i).code y)) (fun _ y ↦ y) := by
  apply Scale.Near.symm
  exact ((tag w d h).comp_left (fun i ↦ (d i).start)).congr
    (fun i y ↦ eq_sub_of_add_eq ((d i).balance y))

lemma quasi_encode : s.QuasiAdditive (fun i ↦ encode (d i)) :=
  (quasi_bill w d h).comp (w.quasi_toPrimePowerLabels L I)

variable [Fact L.Prime]

lemma encode_toBinaryLabels : s.Near (fun i y ↦ encode (d i) (toBinaryLabels y)) (fun i ↦ (d i).bill) :=
  (quasi_bill w d h).map_near (w.near_toPrimePowerLabels_toBinaryLabels L I)

lemma encode_decode :
    s.Near (fun i y ↦ encode (d i) (decode (d i) y)) (fun _ y ↦ y) :=
  ((encode_toBinaryLabels w d h).comp_right (fun i ↦ (d i).code)).trans (audit w d h)

lemma near_lamp : s.Near (fun i x ↦ lamp (d i) x) (fun i ↦ encode (d i)) :=
  near_straighten (fun i ↦ (card_lamp (b i) I).symm) (quasi_encode w d h) (encode_decode w d h)

lemma near_decode : s.Near (fun i y ↦ (lamp (d i)).symm y) (fun i ↦ decode (d i)) :=
  near_straighten_symm (fun i ↦ (card_lamp (b i) I).symm)
    (quasi_encode w d h) (encode_decode w d h)

lemma quasi_lamp : s.QuasiAdditive (fun i x ↦ lamp (d i) x) :=
  (near_lamp w d h).symm.quasi (quasi_encode w d h)

lemma code_lamp :
    s.Near (fun i x ↦ (d i).code (lamp (d i) x)) (fun _ x ↦ toPrimePowerLabels L x) := by
  refine ((w.near_toPrimePowerLabels_toBinaryLabels L I).symm.comp_right (fun i x ↦ (d i).code (lamp (d i) x))).trans ?_
  exact (w.quasi_toPrimePowerLabels L I).map_near (((near_decode w d h).symm.comp_right
    (fun i x ↦ lamp (d i) x)).congr_right (fun _ _ ↦ Equiv.symm_apply_apply ..))

/-- A lamp operation audited against a matrix. -/
lemma deliver (M : ∀ i, Matrix I I (R L (b i))) (act : ∀ i, Lamp (b i) I → Lamp (b i) I)
    (ha : s.Near act (fun i y ↦ (d i).bill (labelMap (M i) ((d i).code y)))) :
    s.Near (fun i x ↦ (lamp (d i)).symm (act i (lamp (d i) x))) (fun i ↦ approximateAction (M i)) := by
  have earn := (ha.comp_right (fun i x ↦ lamp (d i) x)).trans
    ((quasi_bill w d h).map_near ((quasi_labelMap M).map_near (code_lamp w d h)))
  have approximateAction := ((near_lamp w d h).comp_right (fun i ↦ approximateAction (M i))).trans
    ((encode_toBinaryLabels w d h).comp_right (fun i x ↦ labelMap (M i) (toPrimePowerLabels L x)))
  exact ((quasi_lamp w d h).symm.map_near (earn.trans approximateAction.symm)).congr_right
    (fun _ _ ↦ Equiv.symm_apply_apply ..)

end

lemma solution (L : ℕ) [Fact L.Prime] (I : Type) [Fintype I] [DecidableEq I] :
    ∃ d : ∀ b, MatrixPermutationModel L I b, MatrixPermutationModel.Good d := by
  choose d h using existsEfficient (I := I) L
  refine ⟨fun b ↦ (d b).device (lamp (d b)), ⟨fun b ↦ (d b).correct _, ?_, ?_, ?_⟩⟩
  · intro ι s b w g
    apply deliver w (fun i ↦ d (b i)) (fun i ↦ h (b i)) (fun i ↦ (g i)⁻¹.val)
      (fun i ↦ (d (b i)).turn (g i)⁻¹.val)
    simpa only [Ledger.code_turn] using
      (audit w (fun i ↦ d (b i)) (fun i ↦ h (b i))).symm.comp_right
        (fun i ↦ (d (b i)).turn (g i)⁻¹.val)
  · intro ι s b w
    exact quasi_lamp w (fun i ↦ d (b i)) (fun i ↦ h (b i))
  · intro ι s b w j v
    apply deliver w (fun i ↦ d (b i)) (fun i ↦ h (b i)) _
      (fun i ↦ (d (b i)).payment j (v i))
    exact ((tag w (fun i ↦ d (b i)) (fun i ↦ h (b i))).comp_left
      (fun i ↦ (d (b i)).share j)).congr
        (fun i y ↦ (add_sub_cancel_right _ _).symm)

end DeviceProof
end

theorem hasMatrixPermutationModels : HasMatrixPermutationModels :=
  ⟨DeviceProof.solution⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.ReadingConstruction
section

/-!
# Construction of submodule measurement charts

Use Smith coordinates to split binary labels according to the cyclic factors of a
modular submodule. A matching turns the approximate splitting into an exact chart with
the prescribed measurement and volume.
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

open OAI.NumberTheory (rescaleZMod)
open OAI.LinearAlgebra (SmithCoordinates)
noncomputable section
namespace SplitProof

open OAI.NumberTheory.Transcendence.Schanuel
open OAI.Analysis Matrix Filter Topology OAI.NumberTheory.Transcendence.Schanuel.Growth
open LimitState
open scoped Alphabet

variable {ι I : Type}

abbrev Box (c : I → ℕ) := ∀ j, ZMod (c j) × ZMod (c j)

def resize {c : I → ℕ} (d : I → ℕ) (x : Box c) : Box d :=
  fun j ↦ (rescaleZMod _ (x j).1, rescaleZMod _ (x j).2)

section

variable {s : Scale ι} (h : Tendsto s.weight s.U (𝓝 0))
  [Finite I] (c d : ι → I → ℕ) [∀ i j, NeZero (c i j)]

include h

lemma quasi_resize :
    s.QuasiAdditive (fun i (x : Box (c i)) ↦ resize (d i) x) :=
  Scale.QuasiAdditive.pi fun j ↦
    have a := quasi_rescaleZMod h (fun i ↦ c i j) (fun i ↦ d i j)
    have b : s.QuasiAdditive (fun i (x : Box (c i)) ↦ x j) := Scale.QuasiAdditive.proj j
    (a.comp (Scale.QuasiAdditive.fst.comp b)).pair (a.comp (Scale.QuasiAdditive.snd.comp b))

lemma near_resize [∀ i j, NeZero (d i j)] (K : ℕ) (le : ∀ i j, c i j ≤ K * d i j) :
    s.Near (fun i (x : Box (c i)) ↦ resize (c i) (resize (d i) x)) (fun _ x ↦ x) :=
  Scale.Near.pi fun j ↦
    have a := near_rescaleZMod_rescaleZMod h (fun i ↦ c i j) (fun i ↦ d i j) K (fun i ↦ le i j)
    (a.comp_right (fun i (x : Box (c i)) ↦ (x j).1)).pair
      (a.comp_right (fun i (x : Box (c i)) ↦ (x j).2))

end

variable {L : ℕ} [Fintype I] [DecidableEq I]

abbrev modulus (L w : ℕ) (_ : I) : ℕ := L ^ depth L w

abbrev Data (L w : ℕ) (I : Type) [Fintype I] [DecidableEq I] := SmithCoordinates (L ^ depth L w) I

namespace Data

section
variable {w : ℕ} (d : Data L w I)

abbrev a (j : I) := (d.cut j).a
abbrev b (j : I) := (d.cut j).b

def hb (j : I) := Nat.log 2 (d.a j)
def cb (j : I) := w - d.hb j

abbrev h (j : I) := 2 ^ d.hb j
abbrev c (j : I) := 2 ^ d.cb j

def residue (x : Label L w I) : Box d.a :=
  fun j ↦ ((d.cut j).residue (x j).1, (d.cut j).residue (x j).2)

/-- Decode into Smith coordinates. -/
def frame (x : ComplexDigits w I) : Label L w I :=
  labelMap d.basis.val (toPrimePowerLabels L x)

def unframe (y : Label L w I) : ComplexDigits w I :=
  toBinaryLabels (labelMap d.basis⁻¹.val y)

/-- Physical label into hot-content residue. -/
def signal (x : ComplexDigits w I) : Box d.a :=
  d.residue (d.frame x)

/-- Signal routed into the physical generator labels. -/
def send (y : Box d.a) : ComplexDigits w I :=
  toBinaryLabels (resize (modulus L w) y)

def receive (z : ComplexDigits w I) : Box d.a :=
  resize d.a (toPrimePowerLabels L z)

/-- Split and convert to binary. -/
def parts (x : Label L w I) : Box d.c × Box d.h :=
  (resize d.c (resize d.b x), resize d.h (d.residue x))

/-- Ideal chart coordinates, before straightening. -/
def coords (x : ComplexDigits w I) : SubBus d.cb × SubBus d.hb :=
  d.parts (d.frame x)

def hotCoord (x : ComplexDigits w I) : SubBus d.hb :=
  resize d.h (d.signal x)

lemma hot_le' (j : I) : d.a j ≤ 2 * d.h j :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le.trans (pow_succ' _ _).le

variable [Fact L.Prime]

lemma hot_le (j : I) : d.h j ≤ d.a j :=
  Nat.pow_log_le_self _ (NeZero.ne _)

lemma budget (j : I) : d.c j * d.h j = 2 ^ w := by
  have le : d.hb j ≤ w :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((d.hot_le j).trans
      ((Nat.le_of_dvd (NeZero.pos _) (d.cut j).dvd).trans (pow_depth_le _ _)))
  rw [c, h, ← pow_add, cb, Nat.sub_add_cancel le]

lemma cold_le (j : I) : d.c j ≤ 2*L * d.b j := by
  apply le_of_mul_le_mul_right _ (NeZero.pos (d.h j))
  rw [d.budget j]
  calc
    _ ≤ L ^ depth L w * L := (lt_pow_depth_mul L w).le
    _ = d.a j * d.b j * L := congrArg (· * L) (d.cut j).eq.symm
    _ ≤ (2 * d.h j) * d.b j * L := by gcongr; exact d.hot_le' j
    _ = _ := by ac_rfl

lemma card : Nat.card (ComplexDigits w I) = Nat.card (SubBus d.cb × SubBus d.hb) := by
  rw [Nat.card_prod, Nat.card_pi, Nat.card_pi, Nat.card_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Line, Nat.card_prod, Bits, Nat.card_zmod]
  rw [← d.budget j]
  ac_rfl

lemma approximateAction_gen (x : ComplexDigits w I) : approximateAction d.gen x = d.send (d.signal x) := by
  rw [OAI.LinearAlgebra.SmithCoordinates.gen, approximateAction_apply, labelMap_mul, send]
  congr 1
  ext j
  · rw [labelMap_fst, diagonal_transpose, mulVec_diagonal]
    exact (OAI.NumberTheory.ModulusFactorization.up_residue _ _).symm
  · rw [labelMap_snd, diagonal_transpose, mulVec_diagonal]
    exact (OAI.NumberTheory.ModulusFactorization.up_residue _ _).symm

lemma undo_inflate (y : Box d.a) : resize d.a (resize (modulus L w) y) = y := by
  ext <;> exact OAI.NumberTheory.ModulusFactorization.down_up _ _

def merge (z : Box d.b) (y : Box d.a) : Label L w I :=
  fun j ↦ ((d.cut j).combine (z j).1 (y j).1, (d.cut j).combine (z j).2 (y j).2)

lemma parts_merge (z : Box d.b) (y : Box d.a) :
    d.parts (d.merge z y) = (resize d.c z, resize d.h y) := by
  have hi : resize d.b (d.merge z y) = z := by
    ext <;> exact OAI.NumberTheory.ModulusFactorization.high_combine ..
  have lo : d.residue (d.merge z y) = y := by
    ext <;> exact OAI.NumberTheory.ModulusFactorization.residue_combine ..
  rw [parts, hi, lo]

def restore (p : SubBus d.cb × SubBus d.hb) : Label L w I :=
  d.merge (resize d.b p.1) (resize d.a p.2)

/-- Actual chart coordinates. -/
def chartEquiv : ComplexDigits w I ≃ (SubBus d.cb × SubBus d.hb) :=
  straighten d.card d.coords (fun p ↦ d.unframe (d.restore p))

def gauge : Gauge L w I :=
  ⟨d.gen, d.cb, d.hb, d.chartEquiv.symm⟩

lemma size_bounds :
    let s := 2 * Real.log (Nat.card (LinearMap.range d.gen.mulVecLin))
    width (SubBus d.hb) ≤ s ∧ s ≤ width (SubBus d.hb) + 2 * Real.log (2 ^ Fintype.card I) := by
  dsimp only
  rw [OAI.LinearAlgebra.SmithCoordinates.card_range]
  have hh : 0 < ∏ j, d.h j := Finset.prod_pos fun _ _ ↦ NeZero.pos _
  have le : ∏ j, d.h j ≤ ∏ j, d.a j := by gcongr; exact d.hot_le _
  have le' : ∏ j, d.a j ≤ (∏ j, d.h j) * 2 ^ Fintype.card I := by
    rw [mul_comm, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    gcongr; exact d.hot_le' _
  have eq : width (SubBus d.hb) = 2 * Real.log (↑(∏ j, d.h j)) := by
    rw [width, Nat.card_pi]
    simp only [Line, Bits, Nat.card_prod, Nat.card_zmod, Finset.prod_mul_distrib]
    rw [← sq, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  have ph : (0:ℝ) < ↑(∏ j, d.h j) := Nat.cast_pos.mpr hh
  have pa : (0:ℝ) < ↑(∏ j, d.a j) := Nat.cast_pos.mpr (hh.trans_le le)
  rw [eq]
  constructor
  · exact mul_le_mul_of_nonneg_left (Real.log_le_log ph (Nat.cast_le.mpr le)) zero_le_two
  · rw [← mul_add, ← Real.log_mul ph.ne' (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log pa (by exact_mod_cast le')) zero_le_two

end
end Data

variable [Fact L.Prime] {w : ι → ℕ}

section
variable {s : Scale ι} (hw : CompatibleRadixScale s w) (d : ∀ i, Data L (w i) I)
include hw

lemma quasi_parts : s.QuasiAdditive (fun i ↦ (d i).parts) := by
  have hi := quasi_resize hw.null (fun i ↦ modulus L (w i)) (fun i ↦ (d i).b)
  have lo : s.QuasiAdditive (fun i ↦ (d i).residue) := by
    apply Scale.QuasiAdditive.of_additive
    intro i x y; ext <;> exact map_add (OAI.NumberTheory.ModulusFactorization.residue _) _ _
  exact ((quasi_resize hw.null (fun i ↦ (d i).b) (fun i ↦ (d i).c)).comp hi).pair
    ((quasi_resize hw.null (fun i ↦ (d i).a) (fun i ↦ (d i).h)).comp lo)

lemma near_parts_restore :
    s.Near (fun i p ↦ (d i).parts ((d i).restore p)) (fun _ p ↦ p) := by
  have hi := near_resize hw.null (fun i ↦ (d i).c) (fun i ↦ (d i).b) (2*L)
    (fun i ↦ (d i).cold_le)
  have lo := near_resize hw.null (fun i ↦ (d i).h) (fun i ↦ (d i).a) 1
    (fun i j ↦ ((d i).hot_le j).trans (one_mul _).ge)
  simp only [Data.restore, Data.parts_merge]
  exact (hi.comp_right (fun _ ↦ Prod.fst)).pair (lo.comp_right (fun _ ↦ Prod.snd))

lemma near_frame_unframe :
    s.Near (fun i y ↦ (d i).frame ((d i).unframe y)) (fun _ y ↦ y) := by
  refine ((quasi_labelMap (fun i ↦ (d i).basis.val)).map_near
    ((hw.near_toPrimePowerLabels_toBinaryLabels L I).comp_right (fun i y ↦ labelMap (d i).basis⁻¹.val y))).congr_right ?_
  intro i y
  rw [← labelMap_mul, Units.inv_mul, labelMap_one]

lemma quasi_coords : s.QuasiAdditive (fun i ↦ (d i).coords) :=
  (quasi_parts hw d).comp ((quasi_labelMap (fun i ↦ (d i).basis.val)).comp (hw.quasi_toPrimePowerLabels L I))

lemma near_chart : s.Near (fun i x ↦ (d i).chartEquiv x) (fun i ↦ (d i).coords) := by
  apply near_straighten (fun i ↦ (d i).card) (quasi_coords hw d)
  exact ((quasi_parts hw d).map_near
    ((near_frame_unframe hw d).comp_right (fun i ↦ (d i).restore))).trans
      (near_parts_restore hw d)

lemma qiso_chart : s.QuasiAdditiveEquiv (fun i ↦ (d i).chartEquiv) :=
  (near_chart hw d).symm.quasi (quasi_coords hw d)

lemma quasi_hotCoord : s.QuasiAdditive (fun i ↦ (d i).hotCoord) :=
  Scale.QuasiAdditive.snd.comp (quasi_coords hw d)

lemma quasi_send : s.QuasiAdditive (fun i ↦ (d i).send) :=
  (hw.quasi_toBinaryLabels L I).comp (quasi_resize hw.null (fun i ↦ (d i).a) (fun i ↦ modulus L (w i)))

lemma quasi_receive : s.QuasiAdditive (fun i ↦ (d i).receive) :=
  (quasi_resize hw.null (fun i ↦ modulus L (w i)) (fun i ↦ (d i).a)).comp (hw.quasi_toPrimePowerLabels L I)

lemma receive_approximateAction :
    s.Near (fun i x ↦ (d i).receive (approximateAction (d i).gen x)) (fun i ↦ (d i).signal) := by
  simp only [Data.approximateAction_gen]
  exact ((quasi_resize hw.null (fun i ↦ modulus L (w i)) (fun i ↦ (d i).a)).map_near
    ((hw.near_toPrimePowerLabels_toBinaryLabels L I).comp_right
      (fun i x ↦ resize (modulus L (w i)) ((d i).signal x)))).congr_right
        (fun i _ ↦ (d i).undo_inflate _)

lemma recover_signal :
    s.Near (fun i x ↦ resize (d i).a ((d i).hotCoord x)) (fun i ↦ (d i).signal) :=
  (near_resize hw.null (fun i ↦ (d i).a) (fun i ↦ (d i).h) 2
    (fun i ↦ (d i).hot_le')).comp_right (fun i ↦ (d i).signal)

end

section

variable [StateSpace.Facts] {B : ScaledFamily ι} {t : ℝ}

lemma back_le_of_factor (ht : 0 ≤ t) {X Y Z : ι → Type} [∀ i, AddCommGroup (X i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, AddCommGroup (Z i)]
    [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)] [∀ i, Alphabet (Z i)]
    {f : ∀ i, X i → Y i} {g : ∀ i, X i → Z i} {k : ∀ i, Y i → Z i}
    (hf : B.QuasiAdditive f) (hk : B.QuasiAdditive k) (fac : B.Near (fun i x ↦ k i (f i x)) g) :
    back g 0 (anchor B _ t) ≤ back f 0 (anchor B _ t) := by
  rw [← back_near (hk.comp hf) fac, back_comp hf hk]
  exact back_mono hf ((band_anchor B Z ht le_rfl).back hk).upper _

variable (hw : CompatibleRadixScale B.toScale w) (d : ∀ i, Data L (w i) I)
include hw

lemma hotCoord_reads (ht : 0 ≤ t) :
    back (fun i ↦ (d i).hotCoord) 0 (anchor B _ t) =
      matrixImage (fun i ↦ (d i).gen) 0 (anchor B _ t) := by
  apply le_antisymm
  · have hr := quasi_resize hw.null (fun i ↦ (d i).a) (fun i ↦ (d i).h)
    exact back_le_of_factor ht (hw.quasi_approximateAction (fun i ↦ (d i).gen))
      (hr.comp (quasi_receive hw d)) (hr.map_near (receive_approximateAction hw d))
  · have hr := quasi_resize hw.null (fun i ↦ (d i).h) (fun i ↦ (d i).a)
    exact back_le_of_factor ht (quasi_hotCoord hw d) ((quasi_send hw d).comp hr)
      (((quasi_send hw d).map_near (recover_signal hw d)).congr_right
        (fun i x ↦ ((d i).approximateAction_gen x).symm))

lemma reads (ht : 0 ≤ t) :
    Gauge.test B (fun i ↦ (d i).gauge) t =
      matrixImage (fun i ↦ (d i).gen) 0 (anchor B _ t) := by
  have he := qiso_chart hw d
  have hn : B.Near (fun i ↦ (d i).hotCoord) (fun i x ↦ ((d i).chartEquiv x).2) :=
    Scale.QuasiAdditive.snd.map_near (near_chart hw d).symm
  rw [← hotCoord_reads hw d ht, back_near (quasi_hotCoord hw d) hn,
    back_comp he.quasi .snd, back_eq_relabel he (le_back .snd _ _), back_snd _ (anchor_mono ht)]
  rfl

end

lemma solution (L : ℕ) [Fact L.Prime] (I : Type) [Fintype I] :
    ∃ g : ∀ w, Port L w I → Gauge L w I, Gauge.Good g := by
  classical
  let d (w) (P : Port L w I) : Data L w I := (OAI.LinearAlgebra.SmithCoordinates.exists_gen P).choose
  have gen (w) (P : Port L w I) : LinearMap.range (d w P).gen.mulVecLin = P :=
    (OAI.LinearAlgebra.SmithCoordinates.exists_gen P).choose_spec
  refine ⟨fun w P ↦ (d w P).gauge,
    ⟨gen, fun hw P ↦ (qiso_chart hw (fun i ↦ d _ (P i))).symm, ?_, ?_⟩⟩
  · intro ι s w hw P
    have bounds (i) := (d _ (P i)).size_bounds
    simp only [gen] at bounds
    let C : ℝ := 2 * Real.log (2 ^ Fintype.card I)
    apply le_antisymm
    · exact s.eval_mono (.of_forall fun i ↦ (bounds i).1)
    · rw [← add_zero (s.eval _), ← eval_const hw.null C, ← s.eval_add]
      exact s.eval_mono (.of_forall fun i ↦ (bounds i).2)
  · intro _ _ _ _ hw P _ ht
    exact reads hw (fun i ↦ d _ (P i)) ht

end SplitProof
end

theorem hasSubmoduleCharts : HasSubmoduleCharts :=
  ⟨SplitProof.solution⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

end
