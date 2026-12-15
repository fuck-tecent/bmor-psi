import Conjectures.Erdos.Oai14Beal.Projection
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PriceView
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorFlat
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorLayout

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/Cone/Sector.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone

export OAI.NumberTheory.Transcendence.Tensor (Plane)
open MeasureTheory ProbabilityTheory

structure Sector where
  lo : ℝ
  hi : ℝ
  lt : lo < hi

theorem Sector.ext {first second : Sector}
    (e0 : first.lo = second.lo)
    (e1 : first.hi = second.hi) : first = second := by
  cases first; cases second; simp_all

namespace Sector

variable {I J : Sector}

instance : Inhabited Sector := ⟨⟨0,1,zero_lt_one⟩⟩

instance : SetLike Sector ℝ where
  coe I := Set.Icc I.lo I.hi
  coe_injective := by
    intro I J h
    obtain ⟨hl, hh⟩ := (Set.Icc_eq_Icc_iff I.lt.le).mp h
    exact Sector.ext hl hh

theorem mem_iff {s : ℝ} : s ∈ I ↔ I.lo ≤ s ∧ s ≤ I.hi := Iff.rfl

instance : PartialOrder Sector := PartialOrder.lift _ SetLike.coe_injective

instance : IsConcreteLE Sector ℝ := ⟨Iff.rfl⟩

theorem le_iff : I ≤ J ↔ J.lo ≤ I.lo ∧ I.hi ≤ J.hi := Set.Icc_subset_Icc_iff I.lt.le

@[simp] theorem lo_mem (I : Sector) : I.lo ∈ I := ⟨le_rfl,I.lt.le⟩
@[simp] theorem hi_mem (I : Sector) : I.hi ∈ I := ⟨I.lt.le,le_rfl⟩

instance : SemilatticeSup Sector where
  sup I J := ⟨min I.lo J.lo, max I.hi J.hi,
    lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le I.lt (le_max_left _ _))⟩
  le_sup_left _ _ := le_iff.mpr ⟨min_le_left .., le_max_left ..⟩
  le_sup_right _ _ := le_iff.mpr ⟨min_le_right .., le_max_right ..⟩
  sup_le _ _ _ hi hj := by
    rw [le_iff] at *
    exact ⟨le_min hi.1 hj.1, max_le hi.2 hj.2⟩

@[simp] theorem lo_sup : (I ⊔ J).lo = min I.lo J.lo := rfl
@[simp] theorem hi_sup : (I ⊔ J).hi = max I.hi J.hi := rfl

end Sector

def up (h : ℝ) : Plane := PiLp.single 2 1 h

def temp (s : ℝ) (a : Plane) : ℝ := a 0 * s + a 1

def topTemp (S : Finset Plane) (s : ℝ) : ℝ :=
  if h : S.Nonempty then S.sup' h (temp s) else 0

def slopeVol : Measure ℝ :=
  ((stdGaussian Plane).withDensity (fun g => ENNReal.ofReal (Real.sqrt (2 * Real.pi) * g 1))).map
    fun g => g 0 / g 1

def Sector.mass (I : Sector) : ℝ := slopeVol.real I

def Sector.width (I : Sector) (f : ℝ → ℝ) : ℝ := ∫ s in (I : Set ℝ), f s ∂slopeVol

def Sector.w (I : Sector) (S : Finset Plane) : ℝ := I.width (topTemp S)

def Sector.dot (I : Sector) (a : Plane) : ℝ := I.width (fun s => temp s a)

variable (s h k c : ℝ) (a b : Plane)

@[simp] theorem temp_up : temp s (up h) = h := by simp [temp, up]

@[simp] theorem up_zero : up 0 = 0 := by simp [up]

theorem up_add : up (h+k) = up h + up k := by
  ext i; simp [up, PiLp.single_apply]; split <;> simp
theorem up_neg : up (-h) = -up h := by
  ext i; simp [up, PiLp.single_apply]; split <;> simp
theorem up_sub : up (h-k) = up h - up k := by rw [sub_eq_add_neg, up_add, up_neg, sub_eq_add_neg]
theorem up_mul (c h : ℝ) : up (c*h) = c • up h := by
  ext i; simp [up, PiLp.single_apply]

@[simp] theorem temp_zero : temp s 0 = 0 := by simp [temp]
@[simp] theorem temp_add : temp s (a + b) = temp s a + temp s b := by simp [temp]; ring
@[simp] theorem temp_neg : temp s (-a) = -temp s a := by simp [temp]; ring
@[simp] theorem temp_sub : temp s (a - b) = temp s a - temp s b := by simp [sub_eq_add_neg]
@[simp] theorem temp_smul : temp s (c • a) = c * temp s a := by simp [temp]; ring

end OAI.NumberTheory.Beal.Cone

end
end
end

/- OAI/NumberTheory/Beal/Cone/PriceModel.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis

structure PriceAt (K : Type) [Field K] where
  av : AbsoluteValue K ℝ
  price : PlanePrice av
  onto : ∀ x : ℝ, 0 < x → ∃ a, av a = x

structure PriceModel where
  K : Type
  [field : Field K]
  core : PriceAt K

instance instNumberTheoryBealConePriceModelPriceModelfield : OAI.fieldType (@PriceModel.field) := @PriceModel.field

namespace PriceAt
variable {K : Type} [Field K] (p : PriceAt K)

theorem ultra : IsNonarchimedean p.av := p.price.ultra

def int : Subring K := {
  carrier := {a | p.av a ≤ 1}
  one_mem' := (map_one p.av).le
  mul_mem' {a b} ha hb := (map_mul p.av a b).le.trans <| (mul_le_of_le_one_left (p.av.nonneg _) ha).trans hb
  zero_mem' := (map_zero p.av).le.trans zero_le_one
  , add_mem' {a b} ha hb := (p.ultra a b).trans (max_le ha hb)
  neg_mem' {a} ha := (p.av.map_neg a).le.trans ha
}

theorem mem_int {a : K} : a ∈ p.int ↔ p.av a ≤ 1 := Iff.rfl

abbrev lab : PriceModel := ⟨K, p⟩

end PriceAt

namespace PriceModel
variable (L : PriceModel)

abbrev av : AbsoluteValue L.K ℝ := L.core.av
abbrev price : PlanePrice L.av := L.core.price
abbrev int : Subring L.K := L.core.int

theorem onto : ∀ x : ℝ, 0 < x → ∃ a, L.av a = x := L.core.onto
theorem ultra : IsNonarchimedean L.av := L.core.ultra
theorem mem_int {a : L.K} : a ∈ L.int ↔ L.av a ≤ 1 := Iff.rfl

end PriceModel
end OAI.NumberTheory.Beal.Cone

end
end
end

/- OAI/NumberTheory/Beal/Angle.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal
open Cone

structure Angle where
  η : ℝ
  pos : 0 < η
  small : η ≤ 1/10
  ω : ℝ
  omega_eq : ω = η^2 / 100
  all : Sector
  left : Sector
  right : Sector
  mid : Sector
  wide : Sector
  left_le : left ≤ all
  right_le : right ≤ all
  mid_le_wide : mid ≤ wide
  wide_le : wide ≤ all
  all_lo : -1 ≤ all.lo
  all_hi : all.hi ≤ 1
  left_lt_wide : left.hi < wide.lo
  wide_lt_right : wide.hi < right.lo
  mass_left : left.mass = ω
  mass_right : right.mass = ω
  mass_mid : mid.mass = ω
  mass_wide_le : wide.mass ≤ (1+η)*ω
  mean_lo : wide.lo < (left.lo + right.lo) / 2
  mean_hi : (left.hi + right.hi) / 2 < wide.hi
  radii_wide {x y z r₁ r₂ r : ℝ} (hx : x ∈ left) (hy : y ∈ right)
      (hz : z ∈ wide) (hr : 0 ≤ r) (he : r₁+r₂=r) (hv : r₁*x+r₂*y=r*z) :
      r₁ ∈ Set.Icc ((1-η)/2*r) ((1+η)/2*r) ∧ r₂ ∈ Set.Icc ((1-η)/2*r) ((1+η)/2*r)

namespace Angle
variable (g : Angle)

lemma omega_pos : 0 < g.ω := by
  rw [g.omega_eq]
  have := g.pos
  positivity

lemma mid_le : g.mid ≤ g.all := g.mid_le_wide.trans g.wide_le

lemma left_lt_mid : g.left.hi < g.mid.lo :=
  g.left_lt_wide.trans_le (Sector.le_iff.mp g.mid_le_wide).1

lemma mid_lt_right : g.mid.hi < g.right.lo :=
  lt_of_le_of_lt (Sector.le_iff.mp g.mid_le_wide).2 g.wide_lt_right

lemma left_lt_right : g.left.hi < g.right.lo :=
  (g.left_lt_mid.trans g.mid.lt).trans g.mid_lt_right

lemma radii {x y z r₁ r₂ r : ℝ} (hx : x ∈ g.left) (hy : y ∈ g.right) (hz : z ∈ g.mid)
    (hr : 0 ≤ r) (he : r₁+r₂=r) (hv : r₁*x+r₂*y=r*z) :
    r₁ ∈ Set.Icc ((1-g.η)/2*r) ((1+g.η)/2*r) ∧ r₂ ∈ Set.Icc ((1-g.η)/2*r) ((1+g.η)/2*r) :=
  g.radii_wide hx hy (g.mid_le_wide hz) hr he hv

@[simp] theorem simpNumberTheoryBealAnglemass_left : OAI.fieldType (@mass_left) := @mass_left
@[simp] theorem simpNumberTheoryBealAnglemass_right : OAI.fieldType (@mass_right) := @mass_right
@[simp] theorem simpNumberTheoryBealAnglemass_mid : OAI.fieldType (@mass_mid) := @mass_mid

def side (b : Bool) : Sector := cond b g.right g.left

@[simp] lemma side_false : g.side false = g.left := rfl
@[simp] lemma side_true : g.side true = g.right := rfl

lemma side_le (b) : g.side b ≤ g.all := by
  cases b
  · exact g.left_le
  · exact g.right_le

@[simp] lemma mass_side (b) : (g.side b).mass = g.ω := by cases b <;> simp

end Angle
end OAI.NumberTheory.Beal

end
end
end

/- OAI/NumberTheory/Beal/Cone/Environment.lean -/
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone

structure Rows (X : Type) where
  ι : Type
  [fintype : Fintype ι]
  α : ι → Type
  tag : ι → Sector
  equiv : X ≃ ∀ i, α i

instance instNumberTheoryBealConeEnvironmentRowsfintype : OAI.fieldType (@Rows.fintype) := @Rows.fintype

variable {X Y Z W κ : Type} {I J : Sector}

def Rows.rel (R : Rows X) (I : Sector) (x x' : X) : Prop :=
  ∀ i, R.tag i ≤ I → R.equiv x i = R.equiv x' i

structure Env (X : Type) where

  rel : Sector → X → X → Prop
  valid : ∃ R : Rows X, R.rel = rel

theorem Env.ext {A B : Env X} (h : ∀ I x x', A.rel I x x' ↔ B.rel I x x') : A = B := by
  have h : A.rel = B.rel := funext fun I => funext fun x => funext fun x' => propext (h I x x')
  cases A; cases B; congr

namespace Rows
variable (R : Rows X)

def env : Env X := ⟨R.rel, R, rfl⟩

instance [Nonempty X] (i : R.ι) : Nonempty (R.α i) := ⟨R.equiv (Classical.arbitrary _) i⟩

instance [Finite X] [Nonempty X] (i : R.ι) : Finite (R.α i) :=
  .of_surjective _ ((Function.surjective_eval i).comp R.equiv.surjective)

def atom (I : Sector) (X : Type) : Rows X where
  ι := Unit
  α _ := X
  tag _ := I
  equiv := (Equiv.funUnique Unit X).symm

theorem atom_rel {x x' : X} :
    (atom I X).rel J x x' ↔ (I ≤ J → x = x') :=
  ⟨fun h => h (), fun h _ => h⟩

def prod (S : Rows Y) : Rows (X × Y) where
  ι := R.ι ⊕ S.ι
  α := Sum.elim R.α S.α
  tag := Sum.elim R.tag S.tag
  equiv := (R.equiv.prodCongr S.equiv).trans
    (Equiv.sumPiEquivProdPi (Sum.elim R.α S.α)).symm

theorem prod_rel (S : Rows Y) {x x' : X × Y} :
    (R.prod S).rel I x x' ↔ R.rel I x.1 x'.1 ∧ S.rel I x.2 x'.2 := by
  refine ⟨fun h => ⟨fun i => h (.inl i), fun j => h (.inr j)⟩, fun h i => ?_⟩
  cases i with
  | inl i => exact h.1 i
  | inr j => exact h.2 j

def pi [Fintype κ] {X : κ → Type} (R : ∀ i, Rows (X i)) : Rows (∀ i, X i) where
  ι := Σ i, (R i).ι
  α p := (R p.1).α p.2
  tag p := (R p.1).tag p.2
  equiv := (Equiv.piCongrRight fun i => (R i).equiv).trans
    (Equiv.piCurry fun i => (R i).α).symm

theorem pi_rel [Fintype κ] {X : κ → Type} (R : ∀ i, Rows (X i)) {x x' : ∀ i, X i} :
    (pi R).rel I x x' ↔ ∀ i, (R i).rel I (x i) (x' i) :=
  ⟨fun h i j => h ⟨i,j⟩, fun h p => h p.1 p.2⟩

end Rows

namespace Env

theorem rows_exists (A : Env X) : ∃ R : Rows X, R.env = A := by
  obtain ⟨R,hR⟩ := A.valid
  exact ⟨R, ext fun I x x' => by rw [← hR]; rfl⟩

def rows (A : Env X) : Rows X := A.rows_exists.choose

@[simp] theorem rows_env (A : Env X) : A.rows.env = A := A.rows_exists.choose_spec

def atom (I : Sector) (X : Type) : Env X where
  rel J x x' := I ≤ J → x = x'
  valid := ⟨Rows.atom I X, funext fun _ => funext fun _ => funext fun _ =>
    propext Rows.atom_rel⟩

instance : Inhabited (Env X) := ⟨atom default X⟩

@[simp] theorem atom_rel {x x' : X} :
    (atom I X).rel J x x' ↔ (I ≤ J → x = x') := Iff.rfl

def prod (A : Env X) (B : Env Y) : Env (X × Y) where
  rel I x x' := A.rel I x.1 x'.1 ∧ B.rel I x.2 x'.2
  valid := by
    obtain ⟨R,rfl⟩ := A.rows_exists
    obtain ⟨S,rfl⟩ := B.rows_exists
    exact ⟨R.prod S, funext fun _ => funext fun _ => funext fun _ => propext (R.prod_rel S)⟩

@[simp] theorem prod_rel {A : Env X} {B : Env Y} {x x' : X × Y} :
    (A.prod B).rel I x x' ↔ A.rel I x.1 x'.1 ∧ B.rel I x.2 x'.2 := Iff.rfl

def pi [Finite κ] {X : κ → Type} (A : ∀ i, Env (X i)) : Env (∀ i, X i) where
  rel I x x' := ∀ i, (A i).rel I (x i) (x' i)
  valid := by
    let := Fintype.ofFinite κ
    choose R hR using fun i => (A i).valid
    refine ⟨Rows.pi R, ?_⟩
    funext I x x'
    simp only [Rows.pi_rel, hR]

@[simp] theorem pi_rel [Finite κ] {X : κ → Type} {A : ∀ i, Env (X i)} {x x' : ∀ i, X i} :
    (pi A).rel I x x' ↔ ∀ i, (A i).rel I (x i) (x' i) := Iff.rfl

def Typed (A : Env X) (I : Sector) (f : X → Y) : Prop :=
  ∀ ⦃x x'⦄, A.rel I x x' → f x = f x'

def Local (A : Env X) (B : Env Y) (f : X → Y) : Prop :=
  ∀ ⦃I x x'⦄, A.rel I x x' → B.rel I (f x) (f x')

def IsIso (A : Env X) (B : Env Y) (f : X ≃ Y) : Prop :=
  ∀ I x x', A.rel I x x' ↔ B.rel I (f x) (f x')

theorem rel_equivalence (A : Env X) (I : Sector) : Equivalence (A.rel I) := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  exact ⟨fun _ _ _ => rfl, fun h i hi => (h i hi).symm,
    fun h k i hi => (h i hi).trans (k i hi)⟩

variable {A : Env X} {B : Env Y} {C : Env Z}
variable {f : X → Y} {g : Y → Z} {x x' : X}

@[simp] theorem rel_refl : A.rel I x x := (A.rel_equivalence I).refl x

theorem rel_anti (hle : I ≤ J) (h : A.rel J x x') : A.rel I x x' := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  exact fun i hi => h i (hi.trans hle)

theorem typed_exists (A : Env X) : ∃ I, A.Typed I id := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  obtain ⟨I,hI⟩ := Finite.exists_le R.tag
  exact ⟨I, fun _ _ h => R.equiv.injective (funext fun i => h i (hI i))⟩

theorem Typed.mono (hf : A.Typed I f) (hle : I ≤ J) : A.Typed J f :=
  fun _ _ h => hf (rel_anti hle h)

theorem Typed.post (hf : A.Typed I f) (g : Y → Z) : A.Typed I (g ∘ f) :=
  fun _ _ h => congrArg g (hf h)

theorem Typed.comp (hg : B.Typed I g) (hf : A.Local B f) : A.Typed I (g ∘ f) :=
  fun _ _ h => hg (hf h)

theorem Local.comp (hg : B.Local C g) (hf : A.Local B f) : A.Local C (g ∘ f) :=
  fun _ _ _ h => hg (hf h)

@[simp] theorem local_atom : A.Local (atom I Y) f ↔ A.Typed I f :=
  ⟨fun h _ _ k => h k le_rfl, fun h _ _ _ k hle => h.mono hle k⟩

@[simp] theorem typed_atom : (atom I X).Typed I f := fun _ _ h => congrArg f (h le_rfl)

@[simp] theorem local_id : A.Local A id := fun _ _ _ h => h

@[simp] theorem local_fst : (A.prod B).Local A Prod.fst := fun _ _ _ h => h.1
@[simp] theorem local_snd : (A.prod B).Local B Prod.snd := fun _ _ _ h => h.2

theorem local_prod {k : X → Y × Z} :
    A.Local (B.prod C) k ↔ A.Local B (Prod.fst ∘ k) ∧ A.Local C (Prod.snd ∘ k) :=
  ⟨fun h => ⟨local_fst.comp h, local_snd.comp h⟩, fun h _ _ _ r => ⟨h.1 r, h.2 r⟩⟩

variable {e : X ≃ Y} {d : Y ≃ Z}

theorem IsIso.local (he : A.IsIso B e) : A.Local B e := fun _ _ _ => (he ..).mp

theorem IsIso.symm (he : A.IsIso B e) : B.IsIso A e.symm := by
  intro I y y'
  rw [he I]
  simp

theorem IsIso.trans (he : A.IsIso B e) (hd : B.IsIso C d) : A.IsIso C (e.trans d) :=
  fun _ _ _ => (he ..).trans (hd ..)

theorem isIso_iff : A.IsIso B e ↔ A.Local B e ∧ B.Local A e.symm := by
  refine ⟨fun h => ⟨h.local, h.symm.local⟩, fun h I x x' => ⟨fun k => h.1 k, fun k => ?_⟩⟩
  simpa using h.2 k

end Env

namespace Rows

@[simp] theorem env_atom : (atom I X).env = Env.atom I X :=
  Env.ext fun _ _ _ => atom_rel

@[simp] theorem env_prod (R : Rows X) (S : Rows Y) :
    (R.prod S).env = R.env.prod S.env :=
  Env.ext fun _ _ _ => R.prod_rel S

@[simp] theorem env_pi [Fintype κ] {X : κ → Type} (R : ∀ i, Rows (X i)) :
    (pi R).env = Env.pi (fun i => (R i).env) :=
  Env.ext fun _ _ _ => pi_rel _

end Rows
end OAI.NumberTheory.Beal.Cone

end
end
end

/- OAI/NumberTheory/Beal/Cone/Family.lean -/
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

structure Fam (K X : Type) where
  idx : Type
  [finite : Finite idx]
  lay : Layout Plane idx
  coeff : X → idx → K

instance instNumberTheoryBealConeFamilyFamfinite : OAI.fieldType (@Fam.finite) := @Fam.finite

namespace Fam
variable {K K' X Y I : Type}

abbrev comap (t : Fam K X) (f : Y → X) : Fam K Y :=
  ⟨t.idx, t.lay, fun y => t.coeff (f y)⟩

abbrev map (t : Fam K X) (f : Plane → Plane) : Fam K X :=
  ⟨t.idx, t.lay.map f, t.coeff⟩

abbrev mapCoeff (t : Fam K X) (f : K → K') : Fam K' X :=
  ⟨t.idx, t.lay, fun x i => f (t.coeff x i)⟩

abbrev unit (K X : Type) [One K] : Fam K X :=
  ⟨Unit, .subsingle .., fun _ _ => 1⟩

abbrev atom [Finite I] (a : Plane) (f : I → X → K) : Fam K X :=
  ⟨I, .atom a I, fun x i => f i x⟩

abbrev basis [Zero K] [One K] [Finite I] (D : Layout Plane I) (e : X → I) : Fam K X :=
  ⟨I, D, fun x i => if e x = i then 1 else 0⟩

abbrev view (K : Type) [Zero K] [One K] [Finite X] (V : View Plane X) : Fam K X :=
  basis V.layout V.encode

abbrev tmul [Mul K] (t u : Fam K X) : Fam K X :=
  ⟨_, t.lay.prod u.lay, fun x p => t.coeff x p.1 * u.coeff x p.2⟩

abbrev tpi [Fintype I] [CommMonoid K] (t : I → Fam K X) : Fam K X :=
  ⟨_, Layout.pi (fun i => (t i).lay), fun x p => ∏ i, (t i).coeff x (p i)⟩

def total [AddCommMonoid K] (t : Fam K X) : t.idx → K :=
  fun i => ∑ᶠ x, t.coeff x i

theorem total_apply [AddCommMonoid K] [Fintype X] (t : Fam K X) (i) :
    t.total i = ∑ x, t.coeff x i := finsum_eq_sum_of_fintype _

variable [CommRing K] {R : Subring K} {t u v : Fam K X}

def Sim (R : Subring K) (t u : Fam K X) : Prop :=
  ∃ f : t.idx × u.idx → R, (t.lay.prod u.lay).Pure f ∧
    ∀ x j, u.coeff x j = ∑ᶠ i, t.coeff x i * f (i,j)

theorem sim_iff [Fintype t.idx] :
    t.Sim R u ↔ ∃ f : t.idx × u.idx → R, (t.lay.prod u.lay).Pure f ∧
      ∀ x j, u.coeff x j = ∑ i, t.coeff x i * f (i,j) := by
  simp only [Sim, finsum_eq_sum_of_fintype]

theorem Sim.trans (h : t.Sim R u) (k : u.Sim R v) : t.Sim R v := by
  let := Fintype.ofFinite t.idx
  let := Fintype.ofFinite u.idx
  rw [sim_iff] at h k ⊢
  obtain ⟨f, hf, e⟩ := h
  obtain ⟨g, hg, e'⟩ := k
  let a (p : (t.idx × v.idx) × u.idx) := (p.1.1, p.2)
  let b (p : (t.idx × v.idx) × u.idx) := (p.2, p.1.2)
  have ha : ((t.lay.prod v.lay).prod u.lay).Local (t.lay.prod u.lay) a :=
    fun _ _ _ h => ⟨h.1.1, h.2⟩
  have hb : ((t.lay.prod v.lay).prod u.lay).Local (u.lay.prod v.lay) b :=
    fun _ _ _ h => ⟨h.2, h.1.2⟩
  refine ⟨_, ((hf.pull ha).mul (hg.pull hb)).contract, ?_⟩
  intro x j
  simp only [e', e, a, b, Finset.sum_mul, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem sim_pull (e : u.idx → t.idx) (hl : u.lay.Local t.lay e)
    (hc : ∀ x j, u.coeff x j = t.coeff x (e j)) :
    t.Sim R u := by
  let := Fintype.ofFinite t.idx
  refine sim_iff.mpr ⟨_, Layout.pure_eq (t.lay.local_fst u.lay)
    (hl.comp (t.lay.local_snd u.lay)), fun x j => ?_⟩
  simp [hc, apply_ite (fun x : R => (x : K))]

theorem sim_refl (t : Fam K X) : t.Sim R t :=
  sim_pull id (fun _ _ _ h => h) (fun _ _ => rfl)

theorem Sim.comap (h : t.Sim R u) (f : Y → X) : (t.comap f).Sim R (u.comap f) := by
  obtain ⟨k,hk,e⟩ := h
  exact ⟨k,hk,fun y => e (f y)⟩

theorem Sim.map (h : t.Sim R u) (f : Plane → Plane) : (t.map f).Sim R (u.map f) := by
  obtain ⟨k,hk,e⟩ := h
  have hk' := hk.map f
  rw [Layout.map_prod] at hk'
  exact ⟨k,hk',e⟩

theorem Sim.tmul {v w : Fam K X} (h : t.Sim R u) (k : v.Sim R w) :
    (t.tmul v).Sim R (u.tmul w) := by
  let := Fintype.ofFinite t.idx
  let := Fintype.ofFinite v.idx
  rw [sim_iff] at h k ⊢
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,d⟩ := k
  let D := (t.tmul v).lay.prod (u.tmul w).lay
  have hl : D.Local (t.lay.prod u.lay) (fun x => (x.1.1,x.2.1)) :=
    fun _ _ _ h => ⟨h.1.1,h.2.1⟩
  have hr : D.Local (v.lay.prod w.lay) (fun x => (x.1.2,x.2.2)) :=
    fun _ _ _ h => ⟨h.1.2,h.2.2⟩
  refine ⟨_, (hf.pull hl).mul (hg.pull hr), ?_⟩
  intro x j
  simp only [Fam.tmul, Fintype.sum_prod_type, e, d, Finset.sum_mul_sum, Subring.coe_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ =>
    mul_mul_mul_comm _ _ _ _

def Init (R : Subring K) (t : Fam K X) : Prop := t.Sim R (unit K X)

theorem init_unit : (unit K X).Init R := sim_refl _

theorem init_coord (i : t.idx) (h : ∀ x, t.coeff x i = 1) : t.Init R :=
  sim_pull (fun _ => i) (fun _ _ _ _ => t.lay.refl ..) (fun x _ => (h x).symm)

theorem Init.tmul (h : t.Init R) (k : u.Init R) : (t.tmul u).Init R :=
  (Sim.tmul h k).trans (init_coord ((),()) (fun _ => mul_one _))

theorem Init.comap (h : t.Init R) (f : Y → X) : (t.comap f).Init R :=
  Sim.comap h f

theorem Init.map (h : t.Init R) (f : Plane → Plane) : (t.map f).Init R :=
  (Sim.map h f).trans (init_coord () (fun _ => rfl))

theorem sim_equiv (e : t.idx ≃ u.idx)
    (hl : ∀ a i j, t.lay.rel a i j ↔ u.lay.rel a (e i) (e j))
    (hc : ∀ x i, t.coeff x i = u.coeff x (e i)) :
    t.Sim R u ∧ u.Sim R t := by
  refine ⟨sim_pull e.symm ?_ ?_, sim_pull e (fun _ _ _ => (hl ..).mp) hc⟩
  · intro a i j
    rw [hl]
    simp
  · intro x i
    rw [hc, e.apply_symm_apply]

end Fam
end OAI.NumberTheory.Beal.Cone

end
end
end

/- OAI/NumberTheory/Beal/Cone/Geometry.lean -/
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone

open MeasureTheory ProbabilityTheory
open Filter Topology
open OAI.NumberTheory.Transcendence.Tensor.Flat
open scoped RealInnerProductSpace Classical

variable {S T : Finset Plane} {a : Plane}

theorem continuous_temp (a : Plane) : Continuous (fun s => temp s a) := by
  unfold temp; fun_prop

theorem continuous_topTemp (S : Finset Plane) : Continuous (topTemp S) := by
  by_cases h : S.Nonempty
  · unfold topTemp; simp only [dite_eq_left h]
    exact Continuous.finset_sup'_apply (f := fun a s => temp s a) h fun _ _ => continuous_temp _
  · unfold topTemp; simp only [dite_eq_right h]; exact continuous_const

@[simp] theorem topTemp_empty (s) : topTemp ∅ s = 0 := by simp [topTemp]

@[simp] theorem topTemp_singleton (a s) : topTemp {a} s = temp s a := by simp [topTemp]

theorem topTemp_insert (h : S.Nonempty) (a s) :
    topTemp (insert a S) s = max (temp s a) (topTemp S s) := by
  rw [topTemp, topTemp, dite_eq_left (Finset.insert_nonempty ..), dite_eq_left h, Finset.sup'_insert h]

@[simp] theorem topTemp_pair (a b s) : topTemp {a,b} s = max (temp s a) (temp s b) :=
  by rw [topTemp_insert (Finset.singleton_nonempty _), topTemp_singleton]

theorem le_topTemp (ha : a ∈ S) (s) : temp s a ≤ topTemp S s := by
  rw [topTemp, dite_eq_left ⟨_, ha⟩]
  exact Finset.le_sup' _ ha

theorem topTemp_le (h : S.Nonempty) {s c} (hc : ∀ a ∈ S, temp s a ≤ c) :
    topTemp S s ≤ c := by
  rw [topTemp, dite_eq_left h]
  exact Finset.sup'_le _ _ hc

theorem topTemp_mono (h : S.Nonempty) (ht : S ⊆ T) (s) : topTemp S s ≤ topTemp T s :=
  topTemp_le h fun _ ha => le_topTemp (ht ha) s

private def half (S : Finset Plane) : Plane → ℝ :=
  ({g : Plane | 0 < g 1} : Set Plane).indicator (Cap.support S)

private lemma wt_top (S : Finset Plane) (g : Plane) :
    (ENNReal.ofReal (√(2 * Real.pi) * g 1)).toReal * topTemp S (g 0 / g 1) =
      √(2 * Real.pi) * half S g := by
  simp only [half, Set.indicator, Set.mem_ofPred_eq]
  split
  · rename_i hg
    rw [ENNReal.toReal_ofReal (by positivity), mul_assoc, Cap.support, topTemp]
    congr 1
    split
    · rw [Finset.mul₀_sup' hg.le]
      congr 1
      ext a
      rw [temp, PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, Real.inner_apply]
      field_simp
    · simp
  · rename_i hg
    rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hg))]
    simp

private lemma half_integrable (S) : Integrable (half S) Cap.μ :=
  (Cap.integrable S).indicator (measurableSet_lt measurable_const (by fun_prop))

theorem integrable_topTemp (S : Finset Plane) : Integrable (topTemp S) slopeVol := by
  rw [slopeVol, integrable_map_measure (continuous_topTemp S).aestronglyMeasurable (by fun_prop),
    integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [Function.comp_apply, smul_eq_mul, wt_top]
  exact (half_integrable S).const_mul _

private lemma integral_half (S) :
    (∫ s, topTemp S s ∂slopeVol) = √(2 * Real.pi) * ∫ g, half S g ∂Cap.μ := by
  rw [slopeVol, integral_map (by fun_prop) (continuous_topTemp S).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [smul_eq_mul, wt_top, integral_const_mul]

private lemma half_add (S) : ∀ᵐ g ∂Cap.μ,
    half S g + half (S.image (-·)) (-g) = Cap.support S g := by
  have hu : up 1 ≠ 0 := by
    intro h
    have := congrArg (fun x : Plane => x 1) h
    simp [up] at this
  filter_upwards [Cap.projection_ae hu] with g hg
  have h : Cap.support (S.image (-·)) (-g) = Cap.support S g := by
    simp [Cap.support, Finset.sup'_image]
  simp [up, PiLp.inner_apply] at hg
  rcases lt_or_gt_of_ne hg with hg|hg
  · simp [half, Set.indicator, hg, hg.not_gt, h]
  · simp [half, Set.indicator, hg, hg.not_gt]

theorem width_eq_integral_add (S) :
    OAI.NumberTheory.Transcendence.Tensor.Flat.width S =
      (∫ s, topTemp S s ∂slopeVol) + ∫ s, topTemp (S.image (-·)) s ∂slopeVol := by
  rw [Cap.width_eq, integral_half, integral_half, ← mul_add]
  have m : MeasurePreserving (fun g => -g) Cap.μ Cap.μ :=
    ⟨by fun_prop, stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩
  let T := S.image (-·)
  have e : (∫ g, half T (-g) ∂Cap.μ) = ∫ g, half T g ∂Cap.μ := by
    rw [← integral_map (f := half T) m.measurable.aemeasurable
      (by rw [m.map_eq]; exact (half_integrable T).aestronglyMeasurable), m.map_eq]
  have i : Integrable (fun g => half T (-g)) Cap.μ :=
    (m.integrable_comp (half_integrable T).aestronglyMeasurable).mpr (half_integrable T)
  rw [← e, ← integral_add (half_integrable S) i]
  exact congrArg _ (integral_congr_ae (half_add S)).symm

lemma integrable_temp (a : Plane) : Integrable (fun s => temp s a) slopeVol :=
  (integrable_topTemp {a}).congr (.of_forall (topTemp_singleton a))

lemma integral_abs_temp (a : Plane) : ∫ s, |temp s a| ∂slopeVol = ‖a‖ := by
  rw [← dist_zero_right, ← Cap.width_pair, width_eq_integral_add,
    ← integral_add (integrable_topTemp _) (integrable_topTemp _)]
  refine integral_congr_ae (.of_forall (fun s => ?_))
  simp

instance : IsProbabilityMeasure slopeVol := by
  have h := integral_abs_temp (up 1)
  simp only [temp_up] at h
  simp [up, Measure.real] at h
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h⟩

lemma integrable_slope_sub (u : ℝ) : Integrable (fun s => u-s) slopeVol := by
  simpa [temp, sub_eq_add_neg, add_comm] using integrable_temp !₂[-1,u]

lemma integral_abs_sub (u : ℝ) :
    ∫ s, |u-s| ∂slopeVol = √(1+u^2) := by
  have e := integral_abs_temp !₂[-1,u]
  rw [EuclideanSpace.norm_eq] at e
  simpa [temp, sub_eq_add_neg, add_comm, Fin.sum_univ_two] using e

private lemma normDeriv (u : ℝ) : HasDerivAt (fun x => √(1+x^2)) (u / √(1+u^2)) u := by
    convert (((hasDerivAt_id' u).fun_pow 2).const_add 1).sqrt (by positivity) using 1
    norm_num
    field_simp

private lemma cdf_aux (u : ℝ) {B : Set ℝ} (m : MeasurableSet B) (lo : Set.Iio u ⊆ B)
    (hi : B ⊆ Set.Iic u) :
    slopeVol.real B = (1 + u / √(1+u^2)) / 2 := by
  let k := 2 * slopeVol.real B - 1
  have bound (x : ℝ) :
      √(1+u^2) + k*(x-u) ≤ √(1+x^2) := by
    let f := B.indicator (fun _ => 2*(x-u))
    have i : Integrable f slopeVol := (integrable_const _).indicator m
    have e : k*(x-u) = ∫ s, f s - (x-u) ∂slopeVol := by
      rw [integral_sub i (integrable_const _), integral_indicator m]
      simp [k]; ring

    have j : Integrable (fun s => f s - (x-u)) slopeVol := i.sub (integrable_const _)
    rw [e, ← integral_abs_sub, ← integral_abs_sub,
      ← integral_add (integrable_slope_sub u).abs j]
    refine integral_mono ((integrable_slope_sub u).abs.add j) (integrable_slope_sub x).abs ?_
    intro s
    change |u-s| + (f s - (x-u)) ≤ |x-s|
    unfold f
    by_cases hs : s ∈ B
    · rw [abs_of_nonneg (sub_nonneg.mpr (hi hs)), Set.indicator_of_mem hs]
      linarith [le_abs_self (x-s)]
    · have us : u ≤ s := le_of_not_gt (fun h => hs (lo h))
      rw [abs_of_nonpos (sub_nonpos.mpr us), Set.indicator_of_notMem hs]
      linarith [neg_le_abs (x-s)]
  have h : IsLocalMin (fun x => √(1+x^2) - k*x) u := by
    exact .of_forall (fun x => by dsimp; linarith [bound x])
  have := h.hasDerivAt_eq_zero ((normDeriv u).sub ((hasDerivAt_id' u).const_mul k))
  unfold k at this
  linarith

theorem slopeVol_Iic (u : ℝ) :
    slopeVol.real (Set.Iic u) = (1 + u / √(1+u^2)) / 2 :=
  cdf_aux u measurableSet_Iic Set.Iio_subset_Iic_self (le_refl _)

theorem slopeVol_Iio (u : ℝ) :
    slopeVol.real (Set.Iio u) = (1 + u / √(1+u^2)) / 2 :=
  cdf_aux u measurableSet_Iio (le_refl _) Set.Iio_subset_Iic_self

theorem slopeVol_Icc {l h : ℝ} (le : l ≤ h) :
    slopeVol.real (Set.Icc l h) = (h / √(1+h^2) - l / √(1+l^2)) / 2 := by
  rw [← Set.Iic_sdiff_Iio, measureReal_sdiff, slopeVol_Iic, slopeVol_Iio]
  · ring
  · exact Set.Iio_subset_Iic_iff.mpr le
  · exact measurableSet_Iio

instance : NullSingletonClass slopeVol where
  measure_singleton x := by
    simpa [measureReal_eq_zero_iff] using slopeVol_Icc (le_refl x)

namespace Sector

theorem mass_eq (I : Sector) : I.mass =
    (I.hi / √(1+I.hi^2) - I.lo / √(1+I.lo^2)) / 2 :=
  slopeVol_Icc I.lt.le

theorem mass_mvt (I : Sector) :
    ∃ s ∈ I, I.mass = (I.hi-I.lo)/(2*√(1+s^2)^3) := by
  have d (x : ℝ) : HasDerivAt (fun y => y / √(1+y^2)) (1 / √(1+x^2)^3) x := by
    have sq : √(1+x^2)^2 = 1+x^2 := Real.sq_sqrt (by positivity)
    convert! (hasDerivAt_id' x).fun_div (normDeriv x) (by positivity) using 1
    field_simp
    linarith
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope _ _ I.lt
    (fun x _ => (d x).continuousAt.continuousWithinAt) (fun x _ => d x)
  refine ⟨s, ⟨hs.1.le, hs.2.le⟩, ?_⟩
  rw [mass_eq, ← (eq_div_iff (sub_ne_zero.mpr I.lt.ne')).mp he]
  ring

lemma mass_pos (I : Sector) : 0 < I.mass := by
  obtain ⟨s, _, he⟩ := I.mass_mvt
  rw [he]
  have := sub_pos.mpr I.lt
  positivity

lemma mass_le_sub (I : Sector) : I.mass ≤ I.hi-I.lo := by
  obtain ⟨s, _, he⟩ := I.mass_mvt
  rw [he]
  exact div_le_self (sub_nonneg.mpr I.lt.le) (one_le_mul_of_one_le_of_one_le
    (by norm_num) (one_le_pow₀ (Real.one_le_sqrt.mpr (by nlinarith))))

lemma mass_le_one (I : Sector) : I.mass ≤ 1 := measureReal_le_one

end Sector

instance : Measure.IsOpenPosMeasure slopeVol := by
  constructor
  rintro s hs ⟨x,hx⟩
  obtain ⟨b,hb,h⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds (hs.mem_nhds hx))
  have pos := (Sector.mk x b hb).mass_pos
  exact (lt_of_lt_of_le (ENNReal.toReal_pos_iff.mp pos).1 (measure_mono h)).ne'

namespace Sector

variable {I J : Sector}

lemma isCompact (I : Sector) : IsCompact (I : Set ℝ) := isCompact_Icc
lemma isClosed (I : Sector) : IsClosed (I : Set ℝ) := isClosed_Icc
lemma measurableSet (I : Sector) : MeasurableSet (I : Set ℝ) := measurableSet_Icc

lemma mass_mono (h : I ≤ J) : I.mass ≤ J.mass := measureReal_mono h

lemma mass_add (h : I.hi = J.lo) : (I ⊔ J).mass = I.mass + J.mass := by
  rw [mass_eq, mass_eq, mass_eq, lo_sup, hi_sup, min_eq_left (h ▸ I.lt.le),
    max_eq_right (h ▸ J.lt.le), h]
  ring

variable {f g : ℝ → ℝ}

lemma width_congr (h : ∀ s ∈ I, f s = g s) : I.width f = I.width g :=
  setIntegral_congr_fun I.measurableSet h

lemma width_nonneg (h : ∀ s ∈ I, 0 ≤ f s) : 0 ≤ I.width f :=
  setIntegral_nonneg I.measurableSet h

lemma width_mono (h : ∀ s ∈ I, f s ≤ g s) (hf : Continuous f := by first | exact continuous_temp _ | exact continuous_topTemp _ | exact (continuous_temp _).max (continuous_temp _) | exact (continuous_temp _).max continuous_const | exact (continuous_temp _).abs | fun_prop)
    (hg : Continuous g := by first | exact continuous_temp _ | exact continuous_topTemp _ | exact (continuous_temp _).max (continuous_temp _) | exact (continuous_temp _).max continuous_const | exact (continuous_temp _).abs | fun_prop) : I.width f ≤ I.width g :=
  setIntegral_mono_on (hf.continuousOn.integrableOn_compact I.isCompact)
    (hg.continuousOn.integrableOn_compact I.isCompact) I.measurableSet h

lemma width_mono_set (h : I ≤ J) (p : ∀ s ∈ J, 0 ≤ f s) (hf : Continuous f := by first | exact continuous_temp _ | exact continuous_topTemp _ | exact (continuous_temp _).max (continuous_temp _) | exact (continuous_temp _).max continuous_const | exact (continuous_temp _).abs | fun_prop) :
    I.width f ≤ J.width f :=
  setIntegral_mono_set (hf.continuousOn.integrableOn_compact J.isCompact)
    ((ae_restrict_mem J.measurableSet).mono p) (.of_forall h)

variable (I)

@[simp] lemma width_const (c : ℝ) : I.width (fun _ => c) = I.mass * c := by
  simp [width, mass]

lemma width_add (hf : Continuous f := by first | exact continuous_temp _ | exact continuous_topTemp _ | exact (continuous_temp _).max (continuous_temp _) | exact (continuous_temp _).max continuous_const | exact (continuous_temp _).abs | fun_prop) (hg : Continuous g := by first | exact continuous_temp _ | exact continuous_topTemp _ | exact (continuous_temp _).max (continuous_temp _) | exact (continuous_temp _).max continuous_const | exact (continuous_temp _).abs | fun_prop) :
    I.width (fun s => f s + g s) = I.width f + I.width g :=
  integral_add (hf.continuousOn.integrableOn_compact I.isCompact)
    (hg.continuousOn.integrableOn_compact I.isCompact)

lemma width_sub (hf : Continuous f := by first | exact continuous_temp _ | exact continuous_topTemp _ | exact (continuous_temp _).max (continuous_temp _) | exact (continuous_temp _).max continuous_const | exact (continuous_temp _).abs | fun_prop) (hg : Continuous g := by first | exact continuous_temp _ | exact continuous_topTemp _ | exact (continuous_temp _).max (continuous_temp _) | exact (continuous_temp _).max continuous_const | exact (continuous_temp _).abs | fun_prop) :
    I.width (fun s => f s - g s) = I.width f - I.width g :=
  integral_sub (hf.continuousOn.integrableOn_compact I.isCompact)
    (hg.continuousOn.integrableOn_compact I.isCompact)

lemma width_neg : I.width (fun s => -f s) = -I.width f := integral_neg _

lemma width_const_mul (c : ℝ) : I.width (fun s => c * f s) = c * I.width f :=
  integral_const_mul ..

lemma width_eq_interval :
    I.width f = ∫ s in I.lo..I.hi, f s ∂slopeVol := by
  rw [intervalIntegral.integral_of_le I.lt.le]
  exact integral_Icc_eq_integral_Ioc

lemma width_split (h : I.hi = J.lo) (hf : Continuous f := by first | exact continuous_temp _ | exact continuous_topTemp _ | exact (continuous_temp _).max (continuous_temp _) | exact (continuous_temp _).max continuous_const | exact (continuous_temp _).abs | fun_prop) :
    (I ⊔ J).width f = I.width f + J.width f := by
  rw [width_eq_interval, width_eq_interval, width_eq_interval, lo_sup, hi_sup,
    min_eq_left (h ▸ I.lt.le), max_eq_right (h ▸ J.lt.le), h,
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]

lemma width_max_add_min (hf : Continuous f := by first | exact continuous_temp _ | exact continuous_topTemp _ | exact (continuous_temp _).max (continuous_temp _) | exact (continuous_temp _).max continuous_const | exact (continuous_temp _).abs | fun_prop) (hg : Continuous g := by first | exact continuous_temp _ | exact continuous_topTemp _ | exact (continuous_temp _).max (continuous_temp _) | exact (continuous_temp _).max continuous_const | exact (continuous_temp _).abs | fun_prop) :
    I.width (fun s => max (f s) (g s)) + I.width (fun s => min (f s) (g s)) =
      I.width f + I.width g := by
  rw [← width_add, ← width_add]
  simp [max_add_min]

lemma dot_add (a b : Plane) : I.dot (a + b) = I.dot a + I.dot b := by
  simp only [dot, temp_add]
  exact width_add I

@[simp] lemma dot_zero : I.dot 0 = 0 := by simp [dot]

lemma dot_neg (a : Plane) : I.dot (-a) = -I.dot a := by simp [dot, width_neg]

lemma dot_sub (a b : Plane) : I.dot (a - b) = I.dot a - I.dot b := by
  simp [sub_eq_add_neg, dot_add, dot_neg]

lemma dot_smul (c : ℝ) (a : Plane) : I.dot (c • a) = c * I.dot a := by
  simp [dot, width_const_mul]

@[simp] lemma dot_up (c : ℝ) : I.dot (up c) = I.mass * c := by simp [dot]

@[simp] lemma w_empty : I.w ∅ = 0 := by
  unfold w
  rw [funext topTemp_empty, width_const, mul_zero]

@[simp] lemma w_singleton (a : Plane) : I.w {a} = I.dot a :=
  I.width_congr fun s _ => topTemp_singleton a s

lemma w_insert (h : S.Nonempty) (a) :
    I.w (insert a S) = I.width (fun s => max (temp s a) (topTemp S s)) :=
  I.width_congr fun s _ => topTemp_insert h a s

lemma w_pair (a b : Plane) :
    I.w {a,b} = I.width (fun s => max (temp s a) (temp s b)) :=
  I.width_congr fun s _ => topTemp_pair a b s

lemma w_le_of_forall (h : ∀ s ∈ I, topTemp S s ≤ topTemp T s) : I.w S ≤ I.w T :=
  width_mono h

lemma w_mono (h : S.Nonempty) (ht : S ⊆ T) : I.w S ≤ I.w T :=
  w_le_of_forall I fun s _ => topTemp_mono h ht s

lemma dot_le_w (h : a ∈ S) : I.dot a ≤ I.w S :=
  width_mono fun s _ => le_topTemp h s

lemma w_nonneg (h : 0 ∈ S) : 0 ≤ I.w S := by simpa using I.dot_le_w h

lemma w_pair_sub (a b : Plane) :
    I.w {a,b} - I.dot b = I.w {a-b, 0} := by
  rw [w_pair, dot, ← width_sub, w_pair]
  simp [← max_sub_sub_right]

lemma w_pair_sub_le_dist (a b : Plane) :
    I.w {a,b} - I.dot b ≤ dist a b := by
  rw [dist_eq_norm, ← integral_abs_temp, w_pair_sub, w_pair]
  simp only [temp_zero]
  exact le_trans
    (width_mono (g := fun s => |temp s (a-b)|) (fun _ _ => max_le (le_abs_self _) (abs_nonneg _)))
    (setIntegral_le_integral (integrable_temp _).abs (.of_forall fun _ => abs_nonneg _))

lemma w_split (h : I.hi = J.lo) : (I ⊔ J).w S = I.w S + J.w S := width_split I h

lemma dot_split (h : I.hi = J.lo) : (I ⊔ J).dot a = I.dot a + J.dot a := width_split I h

end Sector
end OAI.NumberTheory.Beal.Cone

end
end
end

/- OAI/NumberTheory/Beal/Cut.lean -/
section
section
namespace OAI.NumberTheory.Beal
open Cone

structure Cut where
  I : Sector
  J : Sector
  le : J ≤ I

theorem Cut.ext {first second : Cut}
    (e0 : first.I = second.I)
    (e1 : first.J = second.J) : first = second := by
  cases first; cases second; simp_all

def Cut.full (I : Sector) : Cut := ⟨I,I,le_rfl⟩

end OAI.NumberTheory.Beal

end
end

/- OAI/NumberTheory/Beal/Cone/Leg.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone
open scoped Classical

structure Leg (L : PriceModel) (X : Type) where
  space : Submodule L.int (X → L.K)
  fg : space.FG
  one : 1 ∈ space

theorem Leg.ext {L : PriceModel} {X : Type} {first second : Leg L X}
    (e0 : first.space = second.space) : first = second := by
  cases first; cases second; simp_all

namespace Leg
variable {L : PriceModel} {X Y Z I J : Type}

instance : PartialOrder (Leg L X) := PartialOrder.lift space (fun _ _ => Leg.ext)

theorem le_iff {M N : Leg L X} : M ≤ N ↔ M.space ≤ N.space := Iff.rfl

instance : Zero (Leg L X) :=
  ⟨⟨1, by rw [Submodule.one_eq_span]; exact Submodule.fg_span_singleton _,
    Submodule.one_le.mp le_rfl⟩⟩

instance : Add (Leg L X) :=
  ⟨fun M N => ⟨M.space * N.space, M.fg.mul N.fg, by
    simpa using Submodule.mul_mem_mul M.one N.one⟩⟩

@[simp] theorem space_zero : (0 : Leg L X).space = 1 := rfl
@[simp] theorem space_add (M N : Leg L X) : (M + N).space = M.space * N.space := rfl

instance : AddCommMonoid (Leg L X) :=
 { add_assoc M N P := Leg.ext (mul_assoc M.space N.space P.space)
 , zero_add M := Leg.ext (one_mul M.space)
  , add_zero M := Leg.ext (mul_one M.space)
  , add_comm M N := Leg.ext (mul_comm M.space N.space)
 , nsmul := nsmulRec
}

instance : IsOrderedAddMonoid (Leg L X) :=
 { add_le_add_left _ _ h _ := by
    rw [le_iff, space_add, space_add, Submodule.mul_le]
    exact (fun _ hm _ hn => Submodule.mul_mem_mul (h hm) hn)
}

@[simp] theorem nonneg (M : Leg L X) : 0 ≤ M := Submodule.one_le.mpr M.one

def precompHom (L : PriceModel) (g : Y → X) : (X → L.K) →ₐ[L.int] (Y → L.K) :=
  .pi fun y => Pi.evalAlgHom _ _ (g y)

def comap (M : Leg L X) (g : Y → X) : Leg L Y where
  space := M.space.map (precompHom L g).toLinearMap
  fg := M.fg.map _
  one := ⟨1, M.one, rfl⟩

theorem comap_mono {M N : Leg L X} (h : M ≤ N) (g : Y → X) : M.comap g ≤ N.comap g :=
  Submodule.map_mono h

theorem mem_comap {M : Leg L X} {g : Y → X} {f : Y → L.K} :
    f ∈ (M.comap g).space ↔ ∃ u ∈ M.space, u ∘ g = f := Iff.rfl

@[simp] theorem comap_zero (g : Y → X) : (0 : Leg L X).comap g = 0 :=
  Leg.ext (Submodule.map_one _)

@[simp] theorem comap_add (M N : Leg L X) (g : Y → X) :
    (M + N).comap g = M.comap g + N.comap g :=
  Leg.ext (Submodule.map_mul _ _ _)

def Gen (M : Leg L X) (f : I → X → L.K) : Prop :=
  Submodule.span L.int (Set.range f) = M.space

def span (L : PriceModel) [Finite I] (f : I → X → L.K)
    (h : 1 ∈ Submodule.span L.int (Set.range f)) : Leg L X :=
  ⟨_, Submodule.fg_span (Set.finite_range f), h⟩

theorem gen_span [Finite I] (f : I → X → L.K) (h) : (span L f h).Gen f := rfl

variable {M N : Leg L X} {f : I → X → L.K} {g : J → X → L.K}

theorem Gen.mem (h : M.Gen f) (i : I) : f i ∈ M.space := by
  rw [← h]
  exact Submodule.subset_span ⟨_,rfl⟩

theorem Gen.le (h : M.Gen f) (k : ∀ i, f i ∈ N.space) : M ≤ N := by
  rw [le_iff, ← h, Submodule.span_le, Set.range_subset_iff]
  exact k

theorem Gen.unique (h : M.Gen f) (k : N.Gen f) : M = N :=
  Leg.ext (Eq.trans (Eq.symm h) k)

theorem exists_gen (M : Leg L X) : ∃ (n : ℕ) (f : Fin n → X → L.K), M.Gen f :=
  Submodule.fg_iff_exists_fin_generating_family.mp M.fg

theorem gen_zero : (0 : Leg L X).Gen (fun _ : Unit => 1) := by
  rw [Gen, space_zero, Submodule.one_eq_span, Set.range_const]

theorem Gen.add (h : M.Gen f) (k : N.Gen g) :
    (M + N).Gen (fun i : I × J => f i.1 * g i.2) := by
  rw [Gen, space_add, ← h, ← k, Submodule.span_mul_span, ← Set.image2_range]
  rfl

theorem Gen.comap (h : M.Gen f) (g : Y → X) :
    (M.comap g).Gen (fun i => f i ∘ g) := by
  unfold Gen Leg.comap
  dsimp only
  rw [← h, Submodule.map_span, ← Set.range_comp]
  rfl

@[simp] theorem comap_id (M : Leg L X) : M.comap id = M := by
  obtain ⟨_,_,h⟩ := M.exists_gen
  exact (h.comap id).unique h

@[simp] theorem comap_comap (M : Leg L X) (f : Y → X) (g : Z → Y) :
    (M.comap f).comap g = M.comap (f ∘ g) := by
  obtain ⟨_,_,h⟩ := M.exists_gen
  exact ((h.comap f).comap g).unique (h.comap _)

def tapSpace (L : PriceModel) (v : X → Y) : Submodule L.int (X → L.K) := {
  carrier := {f | (∀ x, f x ∈ L.int) ∧ ∀ x x', v x = v x' → f x = f x'}
  zero_mem' := ⟨fun _ => L.int.zero_mem, fun _ _ _ => rfl⟩
  , add_mem' hf hg := ⟨fun x => L.int.add_mem (hf.1 x) (hg.1 x),
    fun x x' h => congrArg₂ (· + ·) (hf.2 x x' h) (hg.2 x x' h)⟩
  smul_mem' a _ hf := ⟨fun x => L.int.mul_mem a.2 (hf.1 x),
    fun x x' h => congrArg (a • ·) (hf.2 x x' h)⟩
}

theorem tapSpace_ind {v : X → Y} (y : Y) :
    (fun x => if v x = y then 1 else 0) ∈ tapSpace L v := by
  constructor
  · intro x; dsimp only; split <;> simp
  · intro x x' h; dsimp only; rw [h]

variable [Finite X] {v : X → Y}

theorem tapSpace_span :
    Submodule.span L.int
      (Set.range (fun i : Set.range v => (fun x => if v x = i then 1 else 0 : X → L.K)))
      = tapSpace L v := by
  apply le_antisymm
  · rw [Submodule.span_le, Set.range_subset_iff]
    exact fun i => tapSpace_ind _
  · intro u hu
    let := Fintype.ofFinite (Set.range v)
    choose r hr using fun i : Set.range v => i.2
    let c (i : Set.range v) : L.int := ⟨u (r i), hu.1 _⟩

    have h : u = ∑ i, c i • (fun x => if v x = i then 1 else 0 : X → L.K) := by
      funext x
      rw [Finset.sum_apply, Finset.sum_eq_single (Set.rangeFactorization v x)]
      · rw [Pi.smul_apply, ite_eq_left (show v x = (Set.rangeFactorization v x).1 from rfl)]
        change u x = u (r (Set.rangeFactorization v x)) * 1
        exact (hu.2 _ _ (hr (Set.rangeFactorization v x)).symm).trans (mul_one _).symm
      · intro i _ hne
        rw [Pi.smul_apply, ite_eq_right, smul_zero]
        exact fun he => hne (Subtype.ext he.symm)
      · simp
    rw [h]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

def tap (L : PriceModel) (v : X → Y) : Leg L X where
  space := tapSpace L v
  fg := by rw [← tapSpace_span]; exact Submodule.fg_span (Set.finite_range _)
  one := ⟨fun _ => L.int.one_mem, fun _ _ _ => rfl⟩

theorem mem_tap {u : X → L.K} :
    u ∈ (tap L v).space ↔ (∀ x, u x ∈ L.int) ∧ ∀ x x', v x = v x' → u x = u x' := Iff.rfl

theorem gen_tap_range :
    (tap L v).Gen (fun i : Set.range v => fun x => if v x = i then 1 else 0) :=
  tapSpace_span

theorem gen_tap :
    (tap L v).Gen (fun y x => if v x = y then 1 else 0) := by
  apply le_antisymm
  · rw [Submodule.span_le, Set.range_subset_iff]
    exact fun y => tapSpace_ind y
  · rw [← gen_tap_range]
    exact Submodule.span_mono (Set.range_subset_iff.mpr (fun i => ⟨i.1,rfl⟩))

@[simp] theorem comap_tap [Finite Z] (r : Z → X) :
    (tap L v).comap r = tap L (v ∘ r) :=
  (gen_tap.comap _).unique gen_tap

theorem mem_add_tap {u : X → L.K}
    (h : ∀ i : Set.range v, ∃ f ∈ M.space, ∀ x, v x = i → u x = f x) :
    u ∈ (M + tap L v).space := by
  choose f hf he using h
  let := Fintype.ofFinite (Set.range v)
  have hu : u = ∑ i, f i * (fun x => if v x = i then 1 else 0 : X → L.K) := by
    funext x
    rw [Finset.sum_apply, Finset.sum_eq_single (Set.rangeFactorization v x)]
    · rw [Pi.mul_apply, ite_eq_left (show v x = (Set.rangeFactorization v x).1 from rfl), mul_one]
      exact he _ _ rfl
    · intro i _ hne
      rw [Pi.mul_apply, ite_eq_right, mul_zero]
      exact fun he => hne (Subtype.ext he.symm)
    · simp
  rw [hu, space_add]
  exact Submodule.sum_mem _ (fun i _ => Submodule.mul_mem_mul (hf i) (gen_tap.mem _))

end Leg
end OAI.NumberTheory.Beal.Cone

end
end
end

/- OAI/NumberTheory/Beal/Cone/Body.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

structure Body (L : PriceModel) (X : Type) where
  lower : Set (Fam L.K X)
  principal : ∃ t : Fam L.K X, lower = {s | t.Sim L.int s}
  init : Fam.unit _ _ ∈ lower

namespace Body
variable {L : PriceModel} {X Y Z : Type}
variable {b c d : Body L X} {t u : Fam L.K X}

def Gen (b : Body L X) (t : Fam L.K X) := b.lower = {s | t.Sim L.int s}

def out (b : Body L X) : Fam L.K X := b.principal.choose

theorem out_gen (b : Body L X) : b.Gen b.out := b.principal.choose_spec

theorem lower_injective : Function.Injective (lower (L := L) (X := X)) := by
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h; cases h; rfl

instance : PartialOrder (Body L X) := PartialOrder.lift lower lower_injective

theorem Gen.mem (h : b.Gen t) : t ∈ b.lower := by rw [h]; exact Fam.sim_refl _

theorem Gen.sim (h : b.Gen t) (hu : u ∈ b.lower) : t.Sim L.int u := by
  rw [h] at hu
  exact hu

theorem Gen.init (h : b.Gen t) : t.Init L.int := h.sim b.init

theorem Gen.le_iff (h : b.Gen t) (k : c.Gen u) :
    b ≤ c ↔ u.Sim L.int t := by
  change b.lower ⊆ c.lower ↔ _
  refine ⟨fun hle => k.sim (hle h.mem), fun hs => ?_⟩
  rw [h,k]
  exact fun _ hv => hs.trans hv

theorem Gen.eq_iff (h : b.Gen t) (k : c.Gen u) :
    b = c ↔ t.Sim L.int u ∧ u.Sim L.int t := by
  rw [le_antisymm_iff, h.le_iff k, k.le_iff h, and_comm]

theorem Gen.unique (h : b.Gen t) (k : c.Gen t) : b = c :=
  lower_injective (Eq.trans h (Eq.symm k))

theorem Gen.change (h : b.Gen t) (hs : t.Sim L.int u) (hr : u.Sim L.int t) : b.Gen u := by
  rw [Gen,h]
  exact Set.ext fun _ => ⟨fun hv => hr.trans hv, fun hv => hs.trans hv⟩

theorem Gen.reindex (h : b.Gen t) (e : t.idx ≃ u.idx)
    (hl : ∀ a i j, t.lay.rel a i j ↔ u.lay.rel a (e i) (e j))
    (hc : ∀ x i, t.coeff x i = u.coeff x (e i)) : b.Gen u :=
  h.change (Fam.sim_equiv e hl hc).1 (Fam.sim_equiv e hl hc).2

def ofFam (L : PriceModel) (t : Fam L.K X) (h : t.Init L.int) : Body L X :=
  ⟨_, ⟨t,rfl⟩, h⟩

theorem ofFam_gen (h : t.Init L.int) : (ofFam L t h).Gen t := rfl

instance : Zero (Body L X) := ⟨ofFam L _ Fam.init_unit⟩

theorem zero_gen : (0 : Body L X).Gen (Fam.unit _ _) := rfl

@[simp] theorem nonneg (b : Body L X) : 0 ≤ b :=
  (zero_gen.le_iff b.out_gen).mpr b.out_gen.init

instance : Add (Body L X) :=
  ⟨fun b c => ofFam L _ (b.out_gen.init.tmul c.out_gen.init)⟩

theorem Gen.add (h : b.Gen t) (k : c.Gen u) : (b + c).Gen (t.tmul u) :=
  (show (b + c).Gen (b.out.tmul c.out) from rfl).change
    ((b.out_gen.sim h.mem).tmul (c.out_gen.sim k.mem))
    ((h.sim b.out_gen.mem).tmul (k.sim c.out_gen.mem))

instance : AddCommMonoid (Body L X) := {
  zero_add b := by
    refine (zero_gen.add b.out_gen).eq_iff b.out_gen |>.mpr ?_
    apply Fam.sim_equiv (Equiv.uniqueProd _ _)
    · intro a i j; exact and_iff_right trivial
    · exact fun _ _ => one_mul _
  , add_zero b := by
    refine (b.out_gen.add zero_gen).eq_iff b.out_gen |>.mpr ?_
    apply Fam.sim_equiv (Equiv.prodUnique _ _)
    · intro a i j; exact and_iff_left trivial
    · exact fun _ _ => mul_one _
  , add_assoc b c d :=
    (((b.out_gen.add c.out_gen).add d.out_gen).eq_iff
      (b.out_gen.add (c.out_gen.add d.out_gen))).mpr <|
      Fam.sim_equiv (Equiv.prodAssoc ..) (fun _ _ _ => and_assoc) (fun _ _ => mul_assoc ..)
  , add_comm b c :=
    ((b.out_gen.add c.out_gen).eq_iff (c.out_gen.add b.out_gen)).mpr <|
      Fam.sim_equiv (Equiv.prodComm ..) (fun _ _ _ => and_comm) (fun _ _ => mul_comm ..)
  nsmul := nsmulRec
}

instance : IsOrderedAddMonoid (Body L X) :=
 { add_le_add_left b c h d :=
    ((b.out_gen.add d.out_gen).le_iff (c.out_gen.add d.out_gen)).mpr
      (((b.out_gen.le_iff c.out_gen).mp h).tmul (Fam.sim_refl d.out))
}

theorem le_add (b c : Body L X) : b ≤ b + c := le_add_of_nonneg_right c.nonneg

def comap (b : Body L X) (f : Y → X) : Body L Y := ofFam L _ (b.out_gen.init.comap f)

theorem Gen.comap (h : b.Gen t) (f : Y → X) : (b.comap f).Gen (t.comap f) :=
  (ofFam_gen _).change ((b.out_gen.sim h.mem).comap f) ((h.sim b.out_gen.mem).comap f)

theorem comap_mono (h : b ≤ c) (f : Y → X) : b.comap f ≤ c.comap f :=
  ((b.out_gen.comap f).le_iff (c.out_gen.comap f)).mpr
    (((b.out_gen.le_iff c.out_gen).mp h).comap f)

@[simp] theorem comap_zero (f : Y → X) : (0 : Body L X).comap f = 0 :=
  (zero_gen.comap f).unique zero_gen

@[simp] theorem comap_add (b c : Body L X) (f : Y → X) :
    (b+c).comap f = b.comap f + c.comap f :=
  ((b.out_gen.add c.out_gen).comap f).unique
    ((b.out_gen.comap f).add (c.out_gen.comap f))

@[simp] theorem comap_id (b : Body L X) : b.comap id = b :=
  (b.out_gen.comap id).unique b.out_gen

@[simp] theorem comap_comap (b : Body L X) (f : Y → X) (g : Z → Y) :
    (b.comap f).comap g = b.comap (f ∘ g) :=
  ((b.out_gen.comap f).comap g).unique (b.out_gen.comap (f ∘ g))

def map (b : Body L X) (f : Plane → Plane) : Body L X := ofFam L _ (b.out_gen.init.map f)

theorem Gen.map (h : b.Gen t) (f : Plane → Plane) : (b.map f).Gen (t.map f) :=
  (ofFam_gen _).change ((b.out_gen.sim h.mem).map f) ((h.sim b.out_gen.mem).map f)

theorem map_mono (h : b ≤ c) (f : Plane → Plane) : b.map f ≤ c.map f :=
  ((b.out_gen.map f).le_iff (c.out_gen.map f)).mpr
    (((b.out_gen.le_iff c.out_gen).mp h).map f)

@[simp] theorem zero_map (f : Plane → Plane) : (0 : Body L X).map f = 0 := by
  apply ((zero_gen.map f).eq_iff zero_gen).mpr
  exact Fam.sim_equiv (Equiv.refl _) (fun _ _ _ => ⟨fun _ => trivial, fun _ _ _ => trivial⟩)
    (fun _ _ => rfl)

@[simp] theorem add_map (b c : Body L X) (f : Plane → Plane) :
    (b+c).map f = b.map f + c.map f := by
  apply ((b.out_gen.add c.out_gen).map f).unique
  dsimp only [Fam.map,Fam.tmul]
  rw [Layout.map_prod]
  exact (b.out_gen.map f).add (c.out_gen.map f)

@[simp] theorem map_id (b : Body L X) : b.map id = b := by
  apply (b.out_gen.map id).unique
  unfold Fam.map
  rw [Layout.map_id]
  exact b.out_gen

@[simp] theorem map_map (b : Body L X) (f g : Plane → Plane) :
    (b.map f).map g = b.map (g ∘ f) := by
  apply ((b.out_gen.map f).map g).unique
  dsimp only [Fam.map]
  rw [← Layout.map_comp]
  exact b.out_gen.map (g ∘ f)

@[simp] theorem comap_map (b : Body L X) (f : Plane → Plane) (g : Y → X) :
    (b.map f).comap g = (b.comap g).map f :=
  ((b.out_gen.map f).comap g).unique ((b.out_gen.comap g).map f)

def shift (b : Body L X) (a : Plane) : Body L X := b.map (· + a)

theorem shift_mono (h : b ≤ c) (a : Plane) : b.shift a ≤ c.shift a :=
  map_mono h _

@[simp] theorem shift_zero (b : Body L X) : b.shift 0 = b := by
  unfold shift
  rw [show (· + (0 : Plane)) = id from funext fun _ => add_zero _, map_id]

@[simp] theorem zero_shift (a : Plane) : (0 : Body L X).shift a = 0 :=
  zero_map _

@[simp] theorem add_shift (b c : Body L X) (a : Plane) :
    (b+c).shift a = b.shift a + c.shift a :=
  by exact add_map ..

@[simp] theorem comap_shift (b : Body L X) (a : Plane) (f : Y → X) :
    (b.shift a).comap f = (b.comap f).shift a :=
  comap_map ..

@[simp] theorem shift_shift (b : Body L X) (a a' : Plane) :
    (b.shift a).shift a' = b.shift (a+a') := by
  unfold shift
  rw [map_map, show (· + a') ∘ (· + a) = (· + (a+a')) from funext fun _ => add_assoc ..]

variable {I : Type*}

@[simp] theorem comap_sum (s : Finset I) (b : I → Body L X) (f : Y → X) :
    (∑ i ∈ s, b i).comap f = ∑ i ∈ s, (b i).comap f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, comap_add, ih]

@[simp] theorem sum_map (s : Finset I) (b : I → Body L X) (f : Plane → Plane) :
    (∑ i ∈ s, b i).map f = ∑ i ∈ s, (b i).map f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, add_map, ih]

@[simp] theorem sum_shift (s : Finset I) (b : I → Body L X) (a : Plane) :
    (∑ i ∈ s, b i).shift a = ∑ i ∈ s, (b i).shift a :=
  sum_map ..

end Body
end OAI.NumberTheory.Beal.Cone

end
end
end

/- OAI/NumberTheory/Beal/Angle/Small.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Angle
open Cone

private def sin (u : ℝ) := u / Real.sqrt (1+u^2)

private lemma abs_error (u : ℝ) : |sin u - u| ≤ |u|^3 := by
  let s := Real.sqrt (1+u^2)
  change |u/s - u| ≤ _
  have hs : 1 ≤ s := Real.one_le_sqrt.mpr (by nlinarith)
  have hsq : s^2 = 1 + u^2 := Real.sq_sqrt (by positivity)
  have hs0 : 0 < s := by linarith
  rw [div_sub' hs0.ne', abs_div, abs_of_pos hs0, div_le_iff₀ hs0]
  calc |u - s*u| = |u| * (s-1) := by
        rw [abs_sub_comm, show s*u - u = u * (s-1) by ring, abs_mul,
          abs_of_nonneg (sub_nonneg.mpr hs)]
    _ ≤ |u| * u^2 := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
    _ ≤ |u| ^ 3 * s := by
        rw [← sq_abs u, ← pow_succ']
        exact le_mul_of_one_le_right (by positivity) hs

variable {η R : ℝ}

private lemma interval
    (he : 0 < η) (hR : R = (1+η)*(η^2/100)) (hR' : R ≤ η/24)
    (c : ℝ) (hc : |c| ≤ η/8) :
    ∃ I : Sector, c-R < I.lo ∧ I.hi < c+R ∧ I.mass = η^2/100 := by
  have hR0 : 0 < R := by rw [hR]; positivity
  have err (u : ℝ) (hu : |u| ≤ η/6) : |sin u - u| ≤ (η/6)^3 :=
    (abs_error u).trans (pow_le_pow_left₀ (abs_nonneg _) hu 3)
  let f (r : ℝ) := (sin (c+r) - sin (c-r))/2
  have low : f 0 < η^2/100 := by simp [f]; positivity
  have high : η^2/100 < f R := by
    have h₁ := err (c+R) (by rw [abs_le]; constructor <;> linarith [abs_le.mp hc])
    have h₂ := err (c-R) (by rw [abs_le]; constructor <;> linarith [abs_le.mp hc])
    unfold f
    linarith [abs_le.mp h₁, abs_le.mp h₂, pow_pos he 3]
  have cont : Continuous f := by unfold f sin; fun_prop (disch := intro; positivity)
  obtain ⟨r, ⟨hr, hr'⟩, hm⟩ :=
    intermediate_value_Ioo hR0.le cont.continuousOn ⟨low, high⟩
  refine ⟨⟨c-r,c+r,by linarith⟩, sub_lt_sub_left hr' c, by simpa using hr',
    (Sector.mass_eq _).trans hm⟩

private lemma share {x y z r₁ r₂ r : ℝ} (he : 0 < η)
    (hR : R ≤ η/24) (hR' : R ≤ η^2/50)
    (x₁ : -η/8-R ≤ x) (x₂ : x ≤ -η/8+R)
    (y₁ : η/8-R ≤ y) (y₂ : y ≤ η/8+R)
    (z₁ : -R ≤ z) (z₂ : z ≤ R)
    (hr : 0 ≤ r) (heq : r₁+r₂=r) (hv : r₁*x+r₂*y=r*z) :
    r₁ ∈ Set.Icc ((1-η)/2*r) ((1+η)/2*r) ∧ r₂ ∈ Set.Icc ((1-η)/2*r) ((1+η)/2*r) := by
  have hy : η/6 ≤ y-x := by linarith
  have key : |r₁-r₂| ≤ r*η := by
    apply le_of_mul_le_mul_right ?_ (show 0 < y-x by linarith)
    rw [← abs_of_pos (show 0 < y-x by linarith)] 
    rw [← abs_mul, abs_of_pos (show 0 < y-x by linarith)]
    have e : (r₁-r₂)*(y-x) = r*(x+y-2*z) := by
      linear_combination -2 * hv + (x+y) * heq
    rw [e, abs_mul, abs_of_nonneg hr, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hr
    have ηhy := mul_le_mul_of_nonneg_left hy he.le
    rw [abs_le]
    constructor <;> linarith
  rw [abs_le] at key
  constructor <;> constructor <;> linarith

theorem exists_angle (he : 0 < η) (he' : η ≤ 1/10) :
    ∃ g : Angle, g.η = η := by
  obtain ⟨R,hReq⟩ := @exists_eq ℝ ((1+η)*(η^2/100))
  have hR0 : 0 < R := by rw [hReq]; positivity
  have hR' : R ≤ η^2/50 := by
    rw [hReq]
    linarith [mul_le_mul_of_nonneg_right he' (sq_nonneg η)]
  have hR : R ≤ η/24 := by linarith [mul_le_mul_of_nonneg_left he' he.le]
  obtain ⟨l, l₁, l₂, lm⟩ := interval he hReq hR (-η/8) (by rw [abs_le]; constructor <;> linarith)
  obtain ⟨r, r₁, r₂, rm⟩ := interval he hReq hR (η/8) (by rw [abs_le]; constructor <;> linarith)
  obtain ⟨m, m₁, m₂, mm⟩ := interval he hReq hR 0 (by rw [abs_zero]; positivity)
  exact ⟨{
    η := η
    pos := he
    small := he'
    ω := η^2/100
    omega_eq := rfl
    all := ⟨-1,1,by norm_num⟩
    left := l
    right := r
    mid := m
    wide := ⟨-R,R,by linarith⟩

    left_le := by simp only [Sector.le_iff]; constructor <;> linarith
    right_le := by simp only [Sector.le_iff]; constructor <;> linarith
    mid_le_wide := by simp only [Sector.le_iff]; constructor <;> linarith
    wide_le := by simp only [Sector.le_iff]; constructor <;> linarith
    all_lo := le_rfl
    all_hi := le_rfl
    left_lt_wide := by dsimp; linarith
    wide_lt_right := by dsimp; linarith
    mass_left := lm
    mass_right := rm
    mass_mid := mm
    mass_wide_le := by
      rw [Sector.mass_eq, ← hReq]
      simp only [neg_sq, neg_div]
      have : R / Real.sqrt (1 + R^2) ≤ R :=
        div_le_self hR0.le (Real.one_le_sqrt.mpr (by nlinarith))
      linarith
    mean_lo := by dsimp; linarith
    mean_hi := by dsimp; linarith
    radii_wide := fun hx hy hz =>
      share he hR hR' (l₁.le.trans hx.1) (hx.2.trans l₂.le)
        (r₁.le.trans hy.1) (hy.2.trans r₂.le) hz.1 hz.2
  }, rfl⟩

def of (η : ℝ) (he : 0 < η) (he' : η ≤ 1/10) : Angle :=
  (exists_angle he he').choose

@[simp] theorem of_eta (he : 0 < η) (he' : η ≤ 1/10) : (of η he he').η = η :=
  (exists_angle he he').choose_spec

instance : Nonempty Angle := ⟨of (1/10) (by norm_num) le_rfl⟩

end OAI.NumberTheory.Beal.Angle

end
end
end

/- OAI/NumberTheory/Beal/Cone/Tap.lean -/
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {X Y I J : Type}

namespace Fam
variable {K : Type} [CommRing K] {R : Subring K}
variable [Finite I] {D : Layout Plane I} {e : X → I}

theorem sim_basis_kernel {t : Fam K X} {k : X × t.idx → R}
    (hk : ((D.view.comap e).prod t.lay.view).Pure k)
    (h : ∀ x j, t.coeff x j = k (x,j)) :
    (basis D e).Sim R t := by
  change ((D.prod t.lay).view.comap (Prod.map e id)).Pure k at hk
  obtain ⟨g,hg,he⟩ := hk.exists_extend
  let := Fintype.ofFinite I
  refine sim_iff.mpr ⟨g,hg, fun x j => ?_⟩
  rw [h, ← he]
  simp [basis]

theorem init_basis : (basis D e).Init R :=
  sim_basis_kernel (View.pure_const _ 1) (fun _ _ => rfl)

theorem sim_basis [Finite J] {D' : Layout Plane J} {g : X → J}
    (h : D'.view.comap g ≤ D.view.comap e) :
    (basis D e).Sim R (basis D' g) := by
  apply sim_basis_kernel (k := fun p => if g p.1 = p.2 then 1 else 0)
  · exact View.pure_eq D'.separates_view (fun _ _ _ k => h k.1) le_sup_right
  · intro x j
    dsimp only [basis]
    split <;> rfl

end Fam

namespace Body
variable (L : PriceModel) [Finite X]

def view (V : View Plane X) : Body L X := ofFam L (Fam.view _ V) Fam.init_basis

def tap (a : Plane) (f : X → Y) : Body L X := view L (.copy a f)

def taps (S : Finset Plane) (f : X → Y) : Body L X := view L (.copies S f)

variable (V W : View Plane X)

theorem view_gen : (view L V).Gen (Fam.view _ V) := rfl

theorem view_mono {V W : View Plane X} (h : V ≤ W) : view L V ≤ view L W :=
  ((view_gen L _).le_iff (view_gen L _)).mpr
    (Fam.sim_basis (by rwa [View.comap_encode, View.comap_encode]))

theorem view_gen_basis [Finite I] (D : Layout Plane I) (e : X → I)
    (h : D.view.comap e = V) :
    (view L V).Gen (Fam.basis D e) :=
  (view_gen L V).change (Fam.sim_basis (by rw [View.comap_encode,h]))
    (Fam.sim_basis (by rw [View.comap_encode,h]))

@[simp] theorem view_bot : view L (⊥ : View Plane X) = 0 := by
  let D := Layout.subsingle Plane Unit
  have hg := view_gen_basis L (⊥ : View Plane X) D (fun _ => ()) (View.ext fun _ _ _ => Iff.rfl)
  apply (hg.eq_iff zero_gen).mpr
  refine Fam.sim_equiv (Equiv.refl _) (fun _ _ _ => Iff.rfl) ?_
  simp [Fam.basis]

theorem view_sup : view L (V ⊔ W) = view L V + view L W := by
  let D := V.layout.prod W.layout
  let e : X → V.Space × W.Space := fun x => (V.encode x, W.encode x)
  have h : D.view.comap e = V ⊔ W := by
    apply View.ext; intros
    simp [D,e]
  apply ((view_gen_basis L _ D e h).eq_iff ((view_gen L V).add (view_gen L W))).mpr
  refine Fam.sim_equiv (Equiv.refl _) (fun _ _ _ => Iff.rfl) ?_
  rintro x ⟨i,j⟩
  by_cases hi : V.encode x = i <;> simp [Fam.tmul,Fam.view,Fam.basis,e,hi]
  split <;> simp_all

@[simp] theorem view_add_self : view L V + view L V = view L V := by
  rw [← view_sup,sup_idem]

theorem view_join {I : Type*} [Fintype I] (v : I → View Plane X) :
    view L (.join v) = ∑ i, view L (v i) := by
  rw [View.join_eq_sup]
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [Finset.sup_insert, view_sup, ih, Finset.sum_insert h]

@[simp] theorem comap_view [Finite Y] (f : Y → X) :
    (view L V).comap f = view L (V.comap f) :=
  ((view_gen L V).comap f).unique <|
    view_gen_basis L _ V.layout (V.encode ∘ f) (by apply View.ext; intros; simp)

@[simp] theorem map_view (p : Plane → Plane) : (view L V).map p = view L (V.map p) :=
  ((view_gen L V).map p).unique <|
    view_gen_basis L _ (V.layout.map p) V.encode (by apply View.ext; intros; simp)

@[simp] theorem shift_view (a : Plane) :
    (view L V).shift a = view L (V.map (· + a)) := map_view ..

variable {Z : Type} (a : Plane) (S T : Finset Plane) (f : X → Y)

@[simp] theorem tap_add_self : tap L a f + tap L a f = tap L a f := view_add_self ..
@[simp] theorem taps_add_self : taps L S f + taps L S f = taps L S f := view_add_self ..

theorem tap_mono {f : X → Y} {g : X → Z} (h : ∀ x x', g x = g x' → f x = f x') :
    tap L a f ≤ tap L a g :=
  view_mono L (fun _ _ _ k ha => h _ _ (k ha))

theorem taps_mono {S T : Finset Plane} {f : X → Y} {g : X → Z} (hs : S ⊆ T)
    (h : ∀ x x', g x = g x' → f x = f x') :
    taps L S f ≤ taps L T g :=
  view_mono L (fun _ _ _ k ha => h _ _ (k (hs ha)))

theorem tap_pair (g : X → Z) :
    tap L a (fun x => (f x, g x)) = tap L a f + tap L a g := by
  unfold tap
  rw [← view_sup]
  exact congrArg _ (View.ext fun _ _ _ => by simp [imp_and])

@[simp] theorem tap_const (y : Y) : tap L a (fun _ : X => y) = 0 := by
  unfold tap; rw [← view_bot]
  exact congrArg _ (View.ext fun _ _ _ => by simp)

@[simp] theorem taps_empty : taps L ∅ f = 0 := by simp [taps]

@[simp] theorem taps_singleton : taps L {a} f = tap L a f := by simp [taps,tap]

theorem taps_union : taps L (S ∪ T) f = taps L S f + taps L T f := by
  simp only [taps,View.copies_union,view_sup]

theorem tap_le_taps {a : Plane} {S : Finset Plane} (ha : a ∈ S) : tap L a f ≤ taps L S f :=
  view_mono L (View.has_copies ha f).copy_le

@[simp] theorem comap_tap [Finite Z] (g : Z → X) :
    (tap L a f).comap g = tap L a (f ∘ g) := comap_view ..

@[simp] theorem comap_taps [Finite Z] (g : Z → X) :
    (taps L S f).comap g = taps L S (f ∘ g) := comap_view ..

@[simp] theorem map_tap (p : Plane → Plane) :
    (tap L a f).map p = tap L (p a) f := by simp only [tap,map_view,View.map_copy]

@[simp] theorem map_taps (p : Plane → Plane) :
    (taps L S f).map p = taps L (S.image p) f := by simp only [taps,map_view,View.map_copies]

@[simp] theorem shift_tap (p : Plane) : (tap L a f).shift p = tap L (a+p) f :=
  map_tap L _ _ (· + p)

@[simp] theorem shift_taps (p : Plane) :
    (taps L S f).shift p = taps L (S.image (· + p)) f := map_taps ..

end Body
end OAI.NumberTheory.Beal.Cone

end
end
end

/- OAI/NumberTheory/Beal/Cone/AtSite.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Leg
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {L : PriceModel} {X Y I J : Type}
variable {M N : Leg L X} {f : I → X → L.K} {g : J → X → L.K}

theorem Gen.sim [Finite I] [Finite J] (hf : M.Gen f) (a : Plane)
    (hg : ∀ j, g j ∈ M.space) : (Fam.atom a f).Sim L.int (Fam.atom a g) := by
  let := Fintype.ofFinite I
  rw [← hf] at hg
  choose k hk using fun j => (Submodule.mem_span_range_iff_exists_fun _).mp (hg j)
  refine Fam.sim_iff.mpr ⟨(fun p => k p.2 p.1), Layout.At.pure (s := a) ?_, ?_⟩
  · intro p q h; dsimp only; rw [h.1 rfl, h.2 rfl]
  · intro x j
    dsimp only [Fam.atom]
    rw [← hk,Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm (k j i : L.K) _

theorem Gen.init [Finite I] (hf : M.Gen f) (a : Plane) : (Fam.atom a f).Init L.int :=
  (hf.sim (g := fun _ : Unit => 1) a (fun _ => M.one)).trans
    (Fam.init_coord () (fun _ => rfl))

private theorem exists_body (M : Leg L X) (a : Plane) :
    ∃ b : Body L X, ∀ (I : Type) [Finite I] (f : I → X → L.K),
      M.Gen f → b.Gen (Fam.atom a f) := by
  obtain ⟨_,_,hg⟩ := M.exists_gen
  exact ⟨Body.ofFam L _ (hg.init a), fun _ _ _ hf =>
    (Body.ofFam_gen _).change (hg.sim a hf.mem) (hf.sim a hg.mem)⟩

def atSite (M : Leg L X) (a : Plane) : Body L X := (exists_body M a).choose

theorem Gen.atSite [Finite I] (hf : M.Gen f) (a : Plane) :
    (M.atSite a).Gen (Fam.atom a f) :=
  (exists_body M a).choose_spec _ _ hf

theorem atSite_mono (h : M ≤ N) (a : Plane) : M.atSite a ≤ N.atSite a := by
  obtain ⟨_,_,hf⟩ := M.exists_gen
  obtain ⟨_,_,hg⟩ := N.exists_gen
  exact ((hf.atSite a).le_iff (hg.atSite a)).mpr (hg.sim a (fun i => h (hf.mem i)))

@[simp] theorem atSite_zero (a : Plane) : (0 : Leg L X).atSite a = 0 :=
  ((gen_zero.atSite a).eq_iff Body.zero_gen).mpr <|
    Fam.sim_equiv (Equiv.refl _) (fun _ _ _ => ⟨fun _ => trivial, fun _ _ => rfl⟩)
      (fun _ _ => rfl)

@[simp] theorem atSite_add (M N : Leg L X) (a : Plane) :
    (M+N).atSite a = M.atSite a + N.atSite a := by
  obtain ⟨_,_,hf⟩ := M.exists_gen
  obtain ⟨_,_,hg⟩ := N.exists_gen
  refine (((hf.add hg).atSite a).eq_iff ((hf.atSite a).add (hg.atSite a))).mpr <|
    Fam.sim_equiv (Equiv.refl _) ?_ (fun _ _ => rfl)
  rintro _ ⟨i,j⟩ ⟨i',j'⟩
  simp [Fam.atom,Fam.tmul,imp_and]

@[simp] theorem comap_atSite (M : Leg L X) (a : Plane) (v : Y → X) :
    (M.atSite a).comap v = (M.comap v).atSite a := by
  obtain ⟨_,_,hf⟩ := M.exists_gen
  exact ((hf.atSite a).comap v).unique ((hf.comap v).atSite a)

@[simp] theorem map_atSite (M : Leg L X) (a : Plane) (p : Plane → Plane) :
    (M.atSite a).map p = M.atSite (p a) := by
  obtain ⟨_,_,hf⟩ := M.exists_gen
  apply ((hf.atSite a).map p).unique
  dsimp only [Fam.map,Fam.atom]
  rw [Layout.map_atom]
  exact hf.atSite (p a)

@[simp] theorem shift_atSite (M : Leg L X) (a p : Plane) :
    (M.atSite a).shift p = M.atSite (a+p) := map_atSite ..

@[simp] theorem tap_atSite [Finite X] (a : Plane) (v : X → Y) :
    (tap L v).atSite a = Body.tap L a v := by
  let D := Layout.atom a (Set.range v)
  let e := Set.rangeFactorization v
  have h : (Body.tap L a v).Gen (Fam.basis D e) :=
    Body.view_gen_basis _ _ _ _ (by apply View.ext; intros; simp [D,e])
  refine ((gen_tap_range.atSite a).eq_iff h).mpr <|
    Fam.sim_equiv (Equiv.refl _) (fun _ _ _ => Iff.rfl) ?_
  simp [Fam.atom,Fam.basis,e,Subtype.ext_iff]

end OAI.NumberTheory.Beal.Cone.Leg

end
end
end

/- OAI/NumberTheory/Beal/Cone/Separation.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

variable {L : PriceModel} {X Y Z : Type} [Finite X]
variable {b c : Body L X} {V : View Plane X} {f : X → Y}

def Encodes (b : Body L X) (f : X → Y) : Prop :=
  ∃ V : View Plane X, b + view L V ≤ b ∧
    ∀ x x', (∀ a, V.rel a x x') → f x = f x'

def Sep (b : Body L X) : Prop := b.Encodes id

theorem Encodes.mono {g : X → Z} (h : b.Encodes f)
    (hf : ∀ x x', f x = f x' → g x = g x') : b.Encodes g := by
  obtain ⟨V,hb,hV⟩ := h
  exact ⟨V,hb,fun x y k => hf x y (hV x y k)⟩

theorem Encodes.add_right (h : b.Encodes f) (c : Body L X) : (b+c).Encodes f := by
  obtain ⟨V,hb,hV⟩ := h
  exact ⟨V,by rw [add_right_comm]; exact add_le_add hb le_rfl,hV⟩

theorem Encodes.add_left (h : b.Encodes f) (c : Body L X) : (c+b).Encodes f := by
  rw [add_comm]; exact h.add_right c

theorem Encodes.pair {g : X → Z} (h : b.Encodes f) (k : b.Encodes g) :
    b.Encodes (fun x => (f x, g x)) := by
  obtain ⟨V,hb,hV⟩ := h
  obtain ⟨W,hc,hW⟩ := k
  refine ⟨V ⊔ W, ?_, fun x y r => Prod.ext (hV x y (fun a => (r a).1))
    (hW x y (fun a => (r a).2))⟩
  rw [view_sup, ← add_assoc]
  exact (add_le_add hb le_rfl).trans hc

theorem Encodes.comap [Finite Z] (h : b.Encodes f) (r : Z → X) :
    (b.comap r).Encodes (f ∘ r) := by
  obtain ⟨V,hb,hV⟩ := h
  exact ⟨V.comap r, by simpa using comap_mono hb r, fun _ _ => hV _ _⟩

theorem Encodes.map (h : b.Encodes f) (p : Plane → Plane) : (b.map p).Encodes f := by
  obtain ⟨V,hb,hV⟩ := h
  exact ⟨V.map p, by simpa using map_mono hb p, fun x y r => hV x y (fun a => r _ a rfl)⟩

theorem encodes_pi {I : Type} [Finite I] {Y : I → Type} {f : X → ∀ i, Y i}
    (h : ∀ i, b.Encodes (fun x => f x i)) : b.Encodes f := by
  choose V hb hV using h
  refine ⟨.join V, ?_, fun x y r => funext fun i => hV i x y (fun a => r a i)⟩
  let := Fintype.ofFinite I
  rw [view_join]
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.sum_insert h, ← add_assoc]
    exact (add_le_add (hb i) le_rfl).trans ih

theorem Sep.encodes (h : b.Sep) (f : X → Y) : b.Encodes f :=
  Encodes.mono h (fun _ _ => congrArg f)

theorem Sep.add_right (h : b.Sep) (c : Body L X) : (b+c).Sep :=
  Encodes.add_right h c

theorem Sep.add_left (h : b.Sep) (c : Body L X) : (c+b).Sep :=
  Encodes.add_left h c

theorem Sep.encodes_comap [Finite Y] (h : b.Sep) (r : Y → X) : (b.comap r).Encodes r :=
  Encodes.comap h r

theorem Sep.comap [Finite Y] (h : b.Sep) {r : Y → X} (hr : Function.Injective r) :
    (b.comap r).Sep :=
  (h.encodes_comap r).mono (fun _ _ e => hr e)

theorem Sep.map (h : b.Sep) (p : Plane → Plane) : (b.map p).Sep :=
  Encodes.map h p

theorem Sep.shift (h : b.Sep) (a : Plane) : (b.shift a).Sep := h.map _

theorem Sep.prod [Finite Y] {c : Body L Y} (h : b.Sep) (k : c.Sep) :
    (b.comap Prod.fst + c.comap Prod.snd).Sep :=
  ((h.encodes_comap Prod.fst).add_right _).pair ((k.encodes_comap Prod.snd).add_left _)

theorem sep_pi {I : Type} [Fintype I] {Y : I → Type} [∀ i, Finite (Y i)]
    {b : ∀ i, Body L (Y i)} (h : ∀ i, (b i).Sep) :
    (∑ i, (b i).comap (fun x : ∀ i, Y i => x i)).Sep := by
  apply encodes_pi
  intro i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  exact ((h i).encodes_comap _).add_right _

theorem sep_view (h : V.Separates) : (view L V).Sep :=
  ⟨V, (view_add_self ..).le, fun _ _ e => h e⟩

@[simp] theorem encodes_tap (a : Plane) (f : X → Y) : (tap L a f).Encodes f :=
  ⟨.copy a f, (view_add_self ..).le, fun _ _ k => k a rfl⟩

@[simp] theorem sep_tap (a : Plane) : (tap L a (id : X → X)).Sep := encodes_tap _ _

theorem encodes_taps {S : Finset Plane} (h : S.Nonempty) (f : X → Y) :
    (taps L S f).Encodes f :=
  ⟨.copies S f, (view_add_self ..).le, fun _ _ k => k _ h.choose_spec⟩

theorem sep_taps {S : Finset Plane} (h : S.Nonempty) :
    (taps L S (id : X → X)).Sep :=
  encodes_taps h _

theorem sep_subsingleton [Subsingleton X] : b.Sep :=
  ⟨⊥, by simp, fun _ _ _ => Subsingleton.elim ..⟩

end OAI.NumberTheory.Beal.Cone.Body

end
end
end

/- OAI/NumberTheory/Beal/Cone/Hold.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {L : PriceModel} {X Y Z : Type} {b c d : Body L X}

def Holds (b c : Body L X) : Prop := b+c ≤ b

theorem Holds.eq (h : Holds b c) : b+c = b := le_antisymm h (b.le_add c)

theorem Holds.mono (h : Holds b c) (hd : d ≤ c) : Holds b d :=
  (add_le_add le_rfl hd).trans h

theorem Holds.add (h : Holds b c) (k : Holds b d) : Holds b (c+d) := by
  rw [Holds,← add_assoc,h.eq]; exact k

theorem Holds.left (h : Holds b c) (d : Body L X) : Holds (d+b) c := by
  rw [Holds,add_assoc,h.eq]

theorem Holds.right (h : Holds b c) (d : Body L X) : Holds (b+d) c := by
  rw [add_comm]; exact h.left _

theorem Holds.comap (h : Holds b c) (f : Y → X) : Holds (b.comap f) (c.comap f) := by
  rw [Holds,← comap_add,h.eq]

theorem Holds.shift (h : Holds b c) (p : Plane) : Holds (b.shift p) (c.shift p) := by
  rw [Holds,← add_shift,h.eq]

theorem Holds.in_sum {I : Type*} {s : Finset I} {v : I → Body L X}
    {i : I} (h : Holds (v i) c) (hi : i ∈ s) :
    Holds (∑ i ∈ s, v i) c := by
  rw [← Finset.add_sum_erase _ _ hi]; exact h.right _

variable [Finite X] {p : Plane} {S : Finset Plane} {f : X → Y}

theorem holds_view {V : View Plane X} : Holds (view L V) (view L V) :=
  (view_add_self ..).le

theorem holds_tap : Holds (tap L p f) (tap L p f) := holds_view

theorem holds_taps : Holds (taps L S f) (taps L S f) := holds_view

theorem Holds.sep (h : Holds b c) (hc : c.Sep) : b.Sep := by
  rw [← h.eq]; exact hc.add_left _

theorem Holds.at_mem (h : Holds b (taps L S f)) (hp : p ∈ S) :
    Holds b (tap L p f) := h.mono (tap_le_taps _ _ hp)

theorem Holds.union {T : Finset Plane} (h : Holds b (taps L S f)) (k : Holds b (taps L T f)) :
    Holds b (taps L (S ∪ T) f) := by
  rw [taps_union]; exact h.add k

theorem Holds.swap {g g' : X → Z} (h : Holds b (taps L S f))
    (he : ∀ x y, f x = f y → (g x = g y ↔ g' x = g' y)) :
    b + taps L S g = b + taps L S g' := by
  rw [← h.eq, add_assoc, add_assoc]
  simp only [taps, ← view_sup]
  apply congrArg (fun V => b + view L V)
  apply View.ext; intro p x y
  simp only [View.rel_sup, View.rel_copies, ← imp_and]
  exact imp_congr_right fun _ => and_congr_right (he x y)

theorem Holds.swap_tap {g g' : X → Z} (h : Holds b (tap L p f))
    (he : ∀ x y, f x = f y → (g x = g y ↔ g' x = g' y)) :
    b + tap L p g = b + tap L p g' := by
  rw [← taps_singleton] at h
  simpa using h.swap he

theorem taps_congr {g : X → Z} (he : ∀ x y, f x = f y ↔ g x = g y) :
    taps L S f = taps L S g :=
  le_antisymm (taps_mono _ Finset.Subset.rfl (fun x y => (he x y).mpr))
    (taps_mono _ Finset.Subset.rfl (fun x y => (he x y).mp))

theorem taps_split {I : Type} [Fintype I] {Z : I → Type} (g : ∀ i, X → Z i)
    (h : ∀ x y, f x = f y ↔ ∀ i, g i x = g i y) :
    taps L S f = ∑ i, taps L S (g i) := by
  simp only [taps, ← view_join]
  apply congrArg
  apply View.ext; intro p x y
  simp only [View.rel_copies,h,View.rel_join]
  exact forall_comm

theorem taps_insert (p : Plane) (S : Finset Plane) (f : X → Y) :
    taps L (insert p S) f = tap L p f + taps L S f := by
  rw [← Finset.singleton_union,taps_union,taps_singleton]

end OAI.NumberTheory.Beal.Cone.Proof

end
end
end
