import Conjectures.Erdos.Ms19VojtaProductCount.NumberField

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Height Subfields

section

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (M : ManySortedModel C)
variable (K : Fam C) [∀ c, Field (K c)] [∀ c, NumberField (K c)]
variable [M.Basic] [M.NumberFieldTheory K] {H : M.R}

def heightField (P : M.R → Prop) (one : P 1)
    (add : ∀ {x y}, P x → P y → P (x + y))
    (mono : ∀ {x y}, P x → 0 ≤ y → y ≤ x → P y) :
    Subfield (M.ty K) := {
  carrier := {x | P (M.height x)}
  zero_mem' := mono one (M.height_nonneg _) (by simp)
  one_mem' := mono one (M.height_nonneg _) (by simp)
  neg_mem' := fun {x} hx => mono hx (M.height_nonneg _) (M.height_neg x).le
  inv_mem' := fun x hx => mono hx (M.height_nonneg _) (M.height_inv x).le
  mul_mem' := fun hx hy =>
    mono (add hx hy) (M.height_nonneg _) (M.height_mul_le _ _)
  , add_mem' := fun hx hy =>
    mono (add one (add hx hy)) (M.height_nonneg _) <|
      (M.height_add_le _ _).trans <| add_le_add_left (by
        linarith only [M.log_le_sub_one_of_pos zero_lt_two]) _ }

def limitedField : Subfield (M.ty K) :=
  M.heightField K Limited Limited.one Limited.add Limited.of_le

def smallField (h : Unlimited H) : Subfield (M.ty K) :=
  M.heightField K (Little H) (Limited.one.little h) Little.add Little.of_le

def modestField (h : Unlimited H) : Subfield (M.ty K) :=
  M.heightField K (Modest H) (Limited.one.modest h) Modest.add Modest.of_le

lemma limited_height_natCast (n : ℕ) : Limited (M.height (n : M.ty K)) :=
  natCast_mem (M.limitedField K) n

variable {M K} {h : Unlimited H} {x : M.ty K}

lemma mem_limitedField : x ∈ M.limitedField K ↔ Limited (M.height x) := .rfl

lemma mem_smallField : x ∈ M.smallField K h ↔ Little H (M.height x) := .rfl

lemma mem_modestField : x ∈ M.modestField K h ↔ Modest H (M.height x) := .rfl

end OAI.NumberTheory.EffectiveVojta.ManySortedModel

end
end
end

-- Field Homomorphism

section

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (M : ManySortedModel C)
variable (K : Fam C) [∀ c, Field (K c)] [∀ c, NumberField (K c)]
variable (L : Fam C) [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L]

namespace Hom

variable {M K L} [M.Basic] [M.NumberFieldTheory K] [M.NumberFieldTheory L] [M.NFHom K L]
variable (f : M.Hom K L)

def map : M.ty K →+* M.ty L where
  toFun := f
  map_zero' := f.map_zero
  map_add' := f.map_add
  map_one' := f.map_one
  map_mul' := f.map_mul

lemma map_apply (x : M.ty K) : f.map x = f x := rfl

lemma injective : Function.Injective f := f.map.injective

lemma abv_comap (v : M.Place L) (x : M.ty K) : (f.comap v).abv x = v.abv (f x) :=
  NFHom.value_comap f v x

lemma logAbs_comap (v : M.Place L) (x : M.ty K) : M.logAbs x (f.comap v) = M.logAbs (f x) v := by
  rw [logAbs_apply, logAbs_apply, f.abv_comap]

lemma pull_logAbs (x : M.ty K) : f.pull (M.logAbs x) = M.logAbs (f x) := by
  apply Cost.ext; intro v
  rw [f.pull_apply, f.logAbs_comap]

omit [M.Basic] [M.NumberFieldTheory K] [M.NumberFieldTheory L] in
lemma logP_comap (v : M.Place L) : (f.comap v).logP = v.logP := by
  simp [Place.logP]

section
omit [M.Basic]

lemma pull_mono {a b} (h : a ≤ b) : f.pull a ≤ f.pull b :=
  Cost.le_iff.mpr fun v => by
    rw [pull_apply, pull_apply]
    exact Cost.le_iff.mp h _

@[simp] lemma pull_zero : f.pull 0 = 0 := by
  apply Cost.ext; intro v; simp

@[simp] lemma pull_add (a b) : f.pull (a + b) = f.pull a + f.pull b := by
  apply Cost.ext; intro v; simp

@[simp] lemma pull_neg (a) : f.pull (-a) = -f.pull a := by
  apply Cost.ext; intro v; simp

@[simp] lemma pull_sub (a b) : f.pull (a - b) = f.pull a - f.pull b := by
  apply Cost.ext; intro v; simp

@[simp] lemma pull_smul (r : M.R) (a) : f.pull (r • a) = r • f.pull a := by
  apply Cost.ext; intro v; simp

@[simp] lemma pull_sup (a b) : f.pull (a ⊔ b) = f.pull a ⊔ f.pull b := by
  apply Cost.ext; intro v; simp

end

def pullLinear : M.Cost K →ₗ[M.R] M.Cost L where
  toFun := f.pull
  map_add' := pull_add f
  map_smul' := pull_smul f

@[simp] lemma pull_abs (a) : f.pull |a| = |f.pull a| := by
  apply Cost.ext; intro v; simp

@[simp] lemma pull_nsmul (n : ℕ) (a) : f.pull (n • a) = n • f.pull a :=
  f.pull_smul (n : M.R) a

variable {ι : Type*} (s : Finset ι)

lemma pull_sum (g : ι → M.Cost K) : f.pull (∑ i ∈ s, g i) = ∑ i ∈ s, f.pull (g i) :=
  map_sum f.pullLinear g s

lemma pull_fold_sup (a) (g : ι → M.Cost K) :
    f.pull (s.fold max a g) = s.fold max (f.pull a) (fun i => f.pull (g i)) := by
  apply Cost.ext; intro v; simp

variable {s}

lemma pull_sup' (hs : s.Nonempty) (g : ι → M.Cost K) :
    f.pull (s.sup' hs g) = s.sup' hs (fun i => f.pull (g i)) := by
  apply Cost.ext; intro v; simp

end Hom

end OAI.NumberTheory.EffectiveVojta.ManySortedModel

end
end
end
