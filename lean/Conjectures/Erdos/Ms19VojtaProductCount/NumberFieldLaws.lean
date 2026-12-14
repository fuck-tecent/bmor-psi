import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcAffineNormalization.Arith_AlgHeight_Basic
import Conjectures.Erdos.Ms19VojtaProductCount.IntegerJetBound
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaManySortedSearch.EffectiveVojta_ManySortedModel_Operations
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaManySortedSearch.EffectiveVojta_ManySortedModel_TheoryExtension

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Field Operations

section

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta

open Transfer

universe u
variable {C : Type u} (M : ManySortedModel C)
variable (K : Fam C) [∀ c, Field (K c)] [∀ c, NumberField (K c)]
variable (L : Fam C) [∀ c, Field (L c)] [∀ c, NumberField (L c)]

class Embeds : Prop where
  nonempty : ∀ c, Nonempty (K c →+* L c)

instance : Embeds Fam.rat K where
  nonempty c := ⟨Rat.castHom (K c)⟩

namespace Fam

def placeTag (K : Fam C) := Tag.join ((OAI.NumberTheory.EffectiveVojta.Tag.atom 471884531153470474146328975)) K.tag
def costTag (K : Fam C) := Tag.join ((OAI.NumberTheory.EffectiveVojta.Tag.atom 161775215832583434767261099)) K.tag
def homTag (K L : Fam C) := Tag.join ((OAI.NumberTheory.EffectiveVojta.Tag.atom 296444440859430769935256221)) (.join K.tag L.tag)

abbrev place : Fam C where
  tag := placeTag K
  ty c := OAI.NumberTheory.Transcendence.Arith.Place (K c)
  nonempty _ := ⟨.inf (Classical.ofNonempty)⟩

abbrev cost : Fam C where
  tag := costTag K
  ty c := StandardArithmetic.Cost (K c)
  nonempty _ := ⟨0⟩

abbrev hom [Embeds K L] : Fam C where
  tag := homTag K L
  ty c := K c →+* L c
  nonempty := Embeds.nonempty

end Fam

namespace ManySortedModel

abbrev Place := M.ty K.place

abbrev Cost := M.ty K.cost

abbrev Hom [Embeds K L] := M.ty (K.hom L)

def degree : M.N :=
  M.fn .nat (.join ((OAI.NumberTheory.EffectiveVojta.Tag.atom 319761681799235783144942505)) K.tag) fun c => Module.finrank ℚ (K c)

def disc : M.R :=
  M.fn .real (.join ((OAI.NumberTheory.EffectiveVojta.Tag.atom 161775216832586434758261055)) K.tag)
    fun c => Real.log |NumberField.discr (K c)| / Module.finrank ℚ (K c)

def ram : M.Cost K :=
  M.fn K.cost ((OAI.NumberTheory.EffectiveVojta.Tag.atom 296444440859440769981256269)) fun c => StandardArithmetic.ram (K c)

def arch (r : M.R) : M.Cost K :=
  M.fn (Fam.arr .real K.cost) ((OAI.NumberTheory.EffectiveVojta.Tag.atom 161775213832568434715261012)) (fun c => StandardArithmetic.arch (K c)) r

def ratHom : M.Hom .rat K :=
  M.fn (Fam.rat.hom K) ((OAI.NumberTheory.EffectiveVojta.Tag.atom 42888608794655816846556885)) fun c => Rat.castHom (K c)

variable {K L}

def height (x : M.ty K) : M.R :=
  M.fn (Fam.arr K .real) ((OAI.NumberTheory.EffectiveVojta.Tag.atom 595495112736654585685582174)) (fun _ => OAI.NumberTheory.Transcendence.Arith.height) x

def logAbs (x : M.ty K) : M.Cost K :=
  M.fn (Fam.arr K K.cost) ((OAI.NumberTheory.EffectiveVojta.Tag.atom 262258640031860251577660148)) (fun _ => StandardArithmetic.logAbs) x

def hit (x : M.ty K) : M.Cost K :=
  M.fn (Fam.arr K K.cost) ((OAI.NumberTheory.EffectiveVojta.Tag.atom 296444440859430769929256210)) (fun _ => StandardArithmetic.hit) x

def mean (f : M.Cost K) : M.R :=
  M.fn (Fam.arr K.cost .real) ((OAI.NumberTheory.EffectiveVojta.Tag.atom 161775225832663434959261219)) (fun _ => StandardArithmetic.mean) f

def mask (p : M.ty (Fam.arr K.place .prop)) (d : M.Cost K) : M.Cost K :=
  M.fn (Fam.arr ((Fam.arr K.place .prop)) (Fam.arr K.cost K.cost)) ((OAI.NumberTheory.EffectiveVojta.Tag.atom 161775225832659434953261234))
    (fun _ => StandardArithmetic.mask) p d

def onSupport (d : M.Cost K) (f : M.ty (Fam.arr K.place .real)) : M.Cost K :=
  M.fn (Fam.arr K.cost (Fam.arr ((Fam.arr K.place .real)) K.cost)) ((OAI.NumberTheory.EffectiveVojta.Tag.atom 11464407368255058711314872))
    (fun _ => StandardArithmetic.onSupport) d f

variable {M}

namespace Place

variable (v : M.Place K)

def value (x : M.ty K) : M.R :=
  M.fn (Fam.arr K.place (Fam.arr K .real)) ((OAI.NumberTheory.EffectiveVojta.Tag.atom 477884592153706474581329317))
    (fun c (v : OAI.NumberTheory.Transcendence.Arith.Place (K c)) x => v.abv x) v x

def IsInf : Prop :=
  M.fn (Fam.arr K.place .prop) ((OAI.NumberTheory.EffectiveVojta.Tag.atom 432884070151403469990325823)) (fun _ => OAI.NumberTheory.Transcendence.Arith.Place.IsInf) v

def prime : M.N :=
  M.fn (Fam.arr K.place .nat) ((OAI.NumberTheory.EffectiveVojta.Tag.atom 471884537153532474366329239)) (fun _ => StandardArithmetic.prime) v

def logP : M.R := M.log (M.ofNat v.prime)

def step : M.R :=
  M.fn (Fam.arr K.place .real) ((OAI.NumberTheory.EffectiveVojta.Tag.atom 161775231832732435215261530)) (fun _ => OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step) v

def Moving : Prop := ∀ n : ℕ, (n : M.N) < v.prime

end Place

namespace Cost

def eval (f : M.Cost K) (v : M.Place K) : M.R :=
  M.fn (Fam.arr K.cost (Fam.arr K.place .real)) ((OAI.NumberTheory.EffectiveVojta.Tag.atom 161775217832608434845261154))
    (fun c (f : StandardArithmetic.Cost (K c)) v => f v) f v

instance : CoeFun (M.Cost K) (fun _ => M.Place K → M.R) where
  coe := eval

instance : SMul M.R (M.Cost K) where
  smul r f := M.fn (Fam.arr .real (Fam.arr K.cost K.cost)) ((OAI.NumberTheory.EffectiveVojta.Tag.atom 161775231832725435189261511)) (fun _ => (· • ·)) r f

end Cost

namespace Hom

variable [Embeds K L]

def apply (f : M.Hom K L) (x : M.ty K) : M.ty L :=
  M.fn (Fam.arr (K.hom L) (Fam.arr K L)) ((OAI.NumberTheory.EffectiveVojta.Tag.atom 456884355152711472733328050))
    (fun c (f : K c →+* L c) x => f x) f x

instance : CoeFun (M.Hom K L) (fun _ => M.ty K → M.ty L) where
  coe := Hom.apply

def comap (f : M.Hom K L) (v : M.Place L) : M.Place K :=
  M.fn (Fam.arr (K.hom L) (Fam.arr L.place K.place)) ((OAI.NumberTheory.EffectiveVojta.Tag.atom 458884378152807472893328116))
    (fun _ => OAI.NumberTheory.Transcendence.Arith.Place.comap) f v

def pull (f : M.Hom K L) (d : M.Cost K) : M.Cost L :=
  M.fn (Fam.arr (K.hom L) (Fam.arr K.cost L.cost)) ((OAI.NumberTheory.EffectiveVojta.Tag.atom 161775228832706435147261475)) (fun _ => StandardArithmetic.pull) f d

end Hom

end ManySortedModel
end OAI.NumberTheory.EffectiveVojta

end
end
end

-- Number Field Laws

section

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (M : ManySortedModel C)
variable (K : Fam C) [∀ c, Field (K c)] [∀ c, NumberField (K c)]

class CostLaws : Prop where
  ext {a b : M.Cost K} : (∀ v, a v = b v) → a = b
  zero_apply (v : M.Place K) : (0 : M.Cost K) v = 0
  plus_apply (a b : M.Cost K) (v) : (a + b) v = a v + b v
  neg_apply (a : M.Cost K) (v) : (-a) v = -a v
  sub_apply (a b : M.Cost K) (v) : (a - b) v = a v - b v
  smul_apply (r : M.R) (a : M.Cost K) (v) : (r • a) v = r * a v
  le_iff {a b : M.Cost K} : a ≤ b ↔ ∀ v, a v ≤ b v
  lt_iff {a b : M.Cost K} : a < b ↔ a ≤ b ∧ ¬ b ≤ a
  sup_apply (a b : M.Cost K) (v) : (a ⊔ b) v = a v ⊔ b v
  inf_apply (a b : M.Cost K) (v) : (a ⊓ b) v = a v ⊓ b v

namespace Cost
export CostLaws (ext zero_apply plus_apply neg_apply sub_apply smul_apply sup_apply inf_apply
  le_iff lt_iff)
@[simp] theorem projectNumberFieldLawszero_apply : (fun {α : Sort _} (_ : α) => α) @zero_apply := @zero_apply
@[simp] theorem projectNumberFieldLawsadd_apply : (fun {α : Sort _} (_ : α) => α) @plus_apply := @plus_apply
@[simp] theorem projectNumberFieldLawsneg_apply : (fun {α : Sort _} (_ : α) => α) @neg_apply := @neg_apply
@[simp] theorem projectNumberFieldLawssub_apply : (fun {α : Sort _} (_ : α) => α) @sub_apply := @sub_apply
@[simp] theorem projectNumberFieldLawssmul_apply : (fun {α : Sort _} (_ : α) => α) @smul_apply := @smul_apply
@[simp] theorem projectNumberFieldLawssup_apply : (fun {α : Sort _} (_ : α) => α) @sup_apply := @sup_apply
@[simp] theorem projectNumberFieldLawsinf_apply : (fun {α : Sort _} (_ : α) => α) @inf_apply := @inf_apply

end Cost

class MeanLaws : Prop where
  mean_add (a b : M.Cost K) : M.mean (a + b) = M.mean a + M.mean b
  mean_smul (r : M.R) (a : M.Cost K) : M.mean (r • a) = r * M.mean a
  mean_mono {a b : M.Cost K} : a ≤ b → M.mean a ≤ M.mean b
  mean_logAbs (x : M.ty K) : M.mean (M.logAbs x) = 0
  mean_arch (r : M.R) : M.mean (M.arch K r) = r
  arch_spec (r : M.R) (v : M.Place K) :
    (v.IsInf → M.arch K r v = r) ∧ (¬ v.IsInf → M.arch K r v = 0)
  mask_spec (p : M.ty (Fam.arr K.place .prop))
      (a : M.Cost K) (v : M.Place K) :
    (p v → M.mask p a v = a v) ∧ (¬ p v → M.mask p a v = 0)
  onSupport_spec (a : M.Cost K) (f) (v) :
    (a v = 0 → M.onSupport a f v = 0) ∧ (a v ≠ 0 → M.onSupport a f v = f v)
  internal_cost_lt (a b : M.Cost K) : M.Internal fun v => a v < b v

export MeanLaws (mean_add mean_smul mean_mono mean_logAbs mean_arch internal_cost_lt)
@[simp] theorem projectNumberFieldLawsmean_add : (fun {α : Sort _} (_ : α) => α) @mean_add := @mean_add
@[simp] theorem projectNumberFieldLawsmean_smul : (fun {α : Sort _} (_ : α) => α) @mean_smul := @mean_smul
@[simp] theorem projectNumberFieldLawsmean_logAbs : (fun {α : Sort _} (_ : α) => α) @mean_logAbs := @mean_logAbs
@[simp] theorem projectNumberFieldLawsmean_arch : (fun {α : Sort _} (_ : α) => α) @mean_arch := @mean_arch

class ValueLaws : Prop where
  value_nonneg (v : M.Place K) (x) : 0 ≤ v.value x
  value_eq_zero (v : M.Place K) (x) : v.value x = 0 ↔ x = 0
  value_mul (v : M.Place K) (x y) : v.value (x * y) = v.value x * v.value y
  value_add (v : M.Place K) (x y) : v.value (x + y) ≤ v.value x + v.value y
  value_add_max (v : M.Place K) : ¬ v.IsInf → ∀ x y, v.value (x + y) ≤ max (v.value x) (v.value y)
  logAbs_apply' (x : M.ty K) (v : M.Place K) : M.logAbs x v = M.log (v.value x)

class PrimeLaws : Prop where
  prime_eq_zero_iff (v : M.Place K) : v.prime = 0 ↔ v.IsInf
  two_le_prime (v : M.Place K) : ¬ v.IsInf → 2 ≤ v.prime
  logAbs_prime (v : M.Place K) : M.logAbs (M.ofNat v.prime) v = -v.logP
  value_ofNat (v : M.Place K) : v.IsInf → ∀ n, v.value (M.ofNat n) = M.ofNat n
  logAbs_ofNat_zero (v : M.Place K) (n) : n < v.prime → M.logAbs (M.ofNat n) v = 0
  logAbs_ofNat_le (v : M.Place K) (n) :
    max (M.logAbs (M.ofNat n) v) (-M.logAbs (M.ofNat n) v) ≤ M.height (M.ofNat n : M.ty K)

namespace Place
export PrimeLaws (prime_eq_zero_iff two_le_prime logAbs_prime logAbs_ofNat_zero)
end Place

class ChargeLaws : Prop where
  ram_nonneg : 0 ≤ M.ram K
  mean_ram_le : M.mean (M.ram K) ≤ M.disc K
  ram_add_step (v : M.Place K) : M.ram K v + v.step = v.logP
  step_nonneg (v : M.Place K) : 0 ≤ v.step
  logP_le (v : M.Place K) : v.logP ≤ M.ofNat (M.degree K) * v.step
  step_le (v : M.Place K) (x) :
    M.logAbs x v ≠ 0 → v.step ≤ max (M.logAbs x v) (-M.logAbs x v)
  hit_spec (x : M.ty K) (v : M.Place K) :
    (M.logAbs x v = 0 → M.hit x v = 0) ∧ (M.logAbs x v ≠ 0 → M.hit x v = v.step)

export ChargeLaws (ram_nonneg mean_ram_le ram_add_step)
namespace Place
export ChargeLaws (step_nonneg logP_le)
end Place

class HeightLaws : Prop where
  degree_rat' : M.degree .rat = 1
  abs_logAbs_le' (v : M.Place K) (x) :
    max (M.logAbs x v) (-M.logAbs x v) ≤ M.ofNat (M.degree K) * M.height x
  degree_pos : 0 < M.degree K
  ratHom_apply (q : M.Q) : M.ratHom K q = M.ofRat q
  mean_abs_logAbs' (x : M.ty K) :
    M.mean (M.logAbs x ⊔ -M.logAbs x) = 2 * M.height x
  height_nonneg (x : M.ty K) : 0 ≤ M.height x
  height_zero : M.height (0 : M.ty K) = 0
  height_one : M.height (1 : M.ty K) = 0
  height_neg (x : M.ty K) : M.height (-x) = M.height x
  height_inv (x : M.ty K) : M.height x⁻¹ = M.height x
  height_mul_le (x y : M.ty K) : M.height (x * y) ≤ M.height x + M.height y
  height_add_le (x y : M.ty K) : M.height (x + y) ≤ M.log 2 + (M.height x + M.height y)

export HeightLaws (degree_pos ratHom_apply height_nonneg height_zero height_one height_neg
  height_inv height_mul_le height_add_le)
@[simp] theorem projectNumberFieldLawsheight_zero : (fun {α : Sort _} (_ : α) => α) @height_zero := @height_zero
@[simp] theorem projectNumberFieldLawsheight_one : (fun {α : Sort _} (_ : α) => α) @height_one := @height_one
@[simp] theorem projectNumberFieldLawsheight_neg : (fun {α : Sort _} (_ : α) => α) @height_neg := @height_neg
@[simp] theorem projectNumberFieldLawsheight_inv : (fun {α : Sort _} (_ : α) => α) @height_inv := @height_inv

variable (L : Fam C) [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L]

class NFHom : Prop where
  map_zero (f : M.Hom K L) : f 0 = 0
  map_one (f : M.Hom K L) : f 1 = 1
  map_add (f : M.Hom K L) (x y) : f (x + y) = f x + f y
  map_mul (f : M.Hom K L) (x y) : f (x * y) = f x * f y
  value_comap (f : M.Hom K L) (v : M.Place L) (x) : (f.comap v).value x = v.value (f x)
  prime_comap (f : M.Hom K L) (v : M.Place L) : (f.comap v).prime = v.prime
  pull_apply (f : M.Hom K L) (d) (v) : f.pull d v = d (f.comap v)
  mean_pull (f : M.Hom K L) (d) : M.mean (f.pull d) = M.mean d
  height_map (f : M.Hom K L) (x) : M.height (f x) = M.height x

namespace Hom
export NFHom (map_zero map_one map_add map_mul prime_comap pull_apply mean_pull height_map)
@[simp] theorem projectNumberFieldLawsprime_comap : (fun {α : Sort _} (_ : α) => α) @prime_comap := @prime_comap
@[simp] theorem projectNumberFieldLawspull_apply : (fun {α : Sort _} (_ : α) => α) @pull_apply := @pull_apply
@[simp] theorem projectNumberFieldLawsmean_pull : (fun {α : Sort _} (_ : α) => α) @mean_pull := @mean_pull
@[simp] theorem projectNumberFieldLawsheight_map : (fun {α : Sort _} (_ : α) => α) @height_map := @height_map
end Hom

end OAI.NumberTheory.EffectiveVojta.ManySortedModel

end
end
end
