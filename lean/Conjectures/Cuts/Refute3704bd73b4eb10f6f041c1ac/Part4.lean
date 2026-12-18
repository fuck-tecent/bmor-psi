import Mathlib
import Conjectures.Cuts.Refute3704bd73b4eb10f6f041c1ac.Part3

/-!
Adapted from the Apache-2.0 formalization by Ruonan Li and Chuandong Xu,
Counterexamples to the KNRS Conjecture from Subdivisions of K_4
(arXiv:2612.01621v1, github.com/Yazum/knrs-counterexamples).
-/

-- Module 68: Projects.HG.KNRS.Counting
section KNRSMod68
/-! # Cardinal upper bounds with explicit error factors

All exponents refer to the size of the base field. The error factor is a
power of q/(q−1) and therefore retains the leading coefficient as q grows.
-/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def budget (q r : ℕ) (a : ℝ) : ℝ := (q : ℝ)^a / margin q ^ r
def AtMost (q : ℕ) (X : Type) (r : ℕ) (a : ℝ) := (Nat.card X : ℝ) ≤ budget q r a

variable {q r t : ℕ} {a b : ℝ} {X Y : Type}

theorem budget_pos (hq : 1 < q) (r : ℕ) (a : ℝ) : 0 < budget q r a :=
  div_pos (Real.rpow_pos_of_pos (by exact_mod_cast Nat.zero_lt_of_lt hq) a)
    (pow_pos (margin_pos hq) r)

theorem budget_mul (hq : 1 < q) (r t : ℕ) (a b : ℝ) :
    budget q (r+t) (a+b) = budget q r a * budget q t b := by
  rw [budget,budget,budget,Real.rpow_add (by exact_mod_cast Nat.zero_lt_of_lt hq),
    pow_add,div_mul_div_comm]

namespace AtMost

theorem nat_iff (hq : 1 < q) (n : ℕ) :
    AtMost q X r n ↔ (Nat.card X : ℝ) * margin q^r ≤ (q:ℝ)^n := by
  rw [AtMost,budget,Real.rpow_natCast,le_div_iff₀ (pow_pos (margin_pos hq) r)]

theorem inj [Finite Y] (f : X → Y) (hf : Function.Injective f)
    (hy : AtMost q Y r a) : AtMost q X r a :=
  (Nat.cast_le.mpr (Nat.card_le_card_of_injective f hf)).trans hy

theorem mono (hq : 1 < q) (h : AtMost q X r a) (hr : r ≤ t) (ha : a ≤ b) :
    AtMost q X t b := by
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  exact h.trans (div_le_div₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hq'.le ha)
    (pow_pos (margin_pos hq) t) (pow_le_pow_of_le_one (margin_pos hq).le (margin_le q) hr))

theorem fibres [Finite X] [Finite Y] (hq : 1 < q) (f : X → Y)
    (hy : AtMost q Y r a) (h : ∀ y, AtMost q {x // f x = y} t b) :
    AtMost q X (r+t) (a+b) := by
  rw [AtMost,budget_mul hq]
  exact (fibre_card_le f h).trans (mul_le_mul_of_nonneg_right hy (budget_pos hq _ _).le)

theorem prod [Finite X] [Finite Y] (hq : 1 < q)
    (hx : AtMost q X r a) (hy : AtMost q Y t b) : AtMost q (X × Y) (r+t) (a+b) := by
  rw [AtMost,budget_mul hq,Nat.card_prod,Nat.cast_mul]
  exact mul_le_mul hx hy (Nat.cast_nonneg _) (budget_pos hq _ _).le

theorem interval [Finite V] [Fintype K] [Finite X] {S : X → Submodule K V}
    {A B : Submodule K V} (hs : Function.Injective S) (ha : ∀ i, A ≤ S i)
    (hb : ∀ i, S i ≤ B) {s : ℕ} (hk : ∀ i, finrank K (S i) = s) :
    AtMost (Fintype.card K) X (s - finrank K A)
      (((s - finrank K A)*(finrank K B-s) : ℕ) : ℝ) :=
  (nat_iff Fintype.one_lt_card _).mpr (interval_count hs ha hb hk)

theorem sym [Finite V] [Fintype K] :
    AtMost (Fintype.card K) (Sym K V) 0 (tri (finrank K V)) := by
  rw [nat_iff Fintype.one_lt_card,card_sym,Nat.cast_pow,pow_zero,mul_one]

end AtMost
end
end HG.KNRS.Tetra
end KNRSMod68

-- Module 69: Projects.HG.KNRS.AffineRestriction
section KNRSMod69
/-! # A nullity condition after restriction to any fixed subspace -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace AtMost
variable [Fintype K] [Fintype V] {W : Type} [AddCommGroup W] [Module K W] [Fintype W]

theorem partial_form {s : ℕ} (hs : s ≤ finrank K W) :
    AtMost (Fintype.card K) {B : Sym K W // s ≤ nullity B} s
      ((tri (finrank K W) : ℝ) - tri s) := by
  rw [AtMost,budget,Real.rpow_sub (by positivity),Real.rpow_natCast,Real.rpow_natCast,
    le_div_iff₀ (pow_pos (margin_pos Fintype.one_lt_card) _),le_div_iff₀ (by positivity)]
  exact nullity_bound hs

theorem fixed_pull {f : W →ₗ[K] V} (hf : Function.Injective f) (A C : Sym K W) :
    AtMost (Fintype.card K) {B : Sym K V // pull f B - A = C} 0
      ((tri (finrank K V) : ℝ) - tri (finrank K W)) := by
  rw [AtMost,budget,pow_zero,div_one,Real.rpow_sub (by positivity),Real.rpow_natCast,
    Real.rpow_natCast,le_div_iff₀ (by positivity),mul_comm]
  exact le_of_eq (by exact_mod_cast affine_count hf A C)

theorem affine {f : W →ₗ[K] V} (hf : Function.Injective f) (A : Sym K W)
    {s : ℕ} (hs : s ≤ finrank K W) {X : Type} [Finite X] {g : X → Sym K V}
    (hg : Function.Injective g) (ht : ∀ x, s ≤ nullity (pull f (g x) - A)) :
    AtMost (Fintype.card K) X s ((tri (finrank K V) : ℝ) - tri s) := by
  let d (x : X) : {B : Sym K W // s ≤ nullity B} := ⟨pull f (g x)-A,ht x⟩
  have h (C : {B : Sym K W // s ≤ nullity B}) :
      AtMost (Fintype.card K) {x // d x = C} 0 ((tri (finrank K V) : ℝ) - tri (finrank K W)) := by
    let e (x : {x // d x = C}) : {B : Sym K V // pull f B - A = C.val} :=
      ⟨g x.val,congrArg Subtype.val x.property⟩
    refine inj e ?_ (fixed_pull hf _ _)
    intro x y he
    have he' := congrArg Subtype.val he
    exact Subtype.ext (hg he')
  have hn := fibres Fintype.one_lt_card d (partial_form hs) h
  rw [Nat.add_zero,show (tri (finrank K W) : ℝ) - tri s +
    ((tri (finrank K V) : ℝ) - tri (finrank K W)) = tri (finrank K V) - (tri s : ℝ) by ring] at hn
  exact hn

end AtMost
end
end HG.KNRS.Tetra
end KNRSMod69

-- Module 70: Projects.HG.KNRS.InverseCount
section KNRSMod70
/-! # Counting a form subject to a rank constraint relative to a fixed form -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace AtRad
variable {R S : Submodule K V} [Fintype K] [Fintype V]

abbrev dualEnum : Fintype (Dual K V) :=
  Fintype.ofInjective (fun f : Dual K V => (f : V → K)) DFunLike.coe_injective

local instance : Fintype (Dual K V) := dualEnum

theorem free_bound (R : Submodule K V) :
    AtMost (Fintype.card K) (AtRad R) 0 (tri (finrank K V-finrank K R)) := by
  have h : finrank K V-finrank K R = finrank K R.dualAnnihilator := by
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq R
    omega
  rw [h]
  exact AtMost.inj inverseForm inverse_injective
    (AtMost.sym (K := K) (V := ↥R.dualAnnihilator))

def excess (B : AtRad R) (C : AtRad S) :=
  nullity (B.val-C.val) - finrank K ↥(R ⊓ S)

omit [Fintype K] in
theorem excess_le (B : AtRad R) (C : AtRad S) :
    B.excess C ≤ finrank K (Common R S) :=
  (B.difference_cost C).trans (LinearMap.ker (B.sharedDiff C).val).finrank_le

omit [Fintype K] in
theorem excess_add (B : AtRad R) (C : AtRad S) :
    B.excess C + finrank K ↥(R ⊓ S) = nullity (B.val-C.val) :=
  Nat.sub_add_cancel (Submodule.finrank_mono (B.shared_radical C))

set_option maxHeartbeats 950000 in
theorem relative_bound (C : AtRad S) (t : ℕ) (R : Submodule K V) :
    AtMost (Fintype.card K) {B : AtRad R // t ≤ B.excess C} t
      ((tri (finrank K V-finrank K R) : ℝ) - tri t) := by
  by_cases ht : t ≤ finrank K (Common R S)
  · have h : finrank K V-finrank K R = finrank K R.dualAnnihilator := by
      have := Subspace.finrank_add_finrank_dualAnnihilator_eq R
      omega
    rw [h]
    let g (B : {B : AtRad R // t ≤ B.excess C}) := B.val.inverseForm
    have hg : Function.Injective g := fun _ _ he => Subtype.ext (inverse_injective he)
    have hf : Function.Injective (fstIn R S) :=
      Submodule.inclusion_injective (Submodule.dualAnnihilator_anti le_sup_left)
    exact AtMost.affine (K := K) (V := ↥R.dualAnnihilator) (W := ↥(Common R S))
      hf (pull (sndIn R S) C.inverseForm) ht hg
      (by
        intro B
        change t ≤ nullity (B.val.sharedDiff C)
        exact B.property.trans (B.val.difference_cost C))
  · haveI : IsEmpty {B : AtRad R // t ≤ B.excess C} :=
      ⟨fun B => ht (B.property.trans (B.val.excess_le C))⟩
    rw [AtMost]
    simpa using (budget_pos (Fintype.one_lt_card (α := K)) t
      ((tri (finrank K V-finrank K R) : ℝ) - tri t)).le

end AtRad
end
end HG.KNRS.Tetra
end KNRSMod70

-- Module 71: Projects.HG.KNRS.FactorCount
section KNRSMod71
/-! # Counting by successive choices, with constraints checked on actual fibres -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace AtMost
variable {q r t w : ℕ} {a b c : ℝ} {X Y Z W : Type}

theorem empty [IsEmpty X] (hq : 1 < q) : AtMost q X r a := by
  letI := Fintype.ofFinite X
  rw [AtMost, Nat.card_eq_fintype_card, Fintype.card_eq_zero,Nat.cast_zero]
  exact (budget_pos hq r a).le

theorem split [Finite X] [Finite Y] (hq : 1 < q) (f : X → Y) (hy : AtMost q Y r a)
    (h : ∀ x, AtMost q {y // f y = f x} t b) : AtMost q X (r+t) (a+b) := by
  apply fibres hq f hy
  intro y
  by_cases he : ∃ x, f x = y
  · obtain ⟨x,rfl⟩ := he
    exact h x
  · haveI : IsEmpty {x // f x = y} := ⟨fun x => he ⟨x.val,x.property⟩⟩
    exact empty hq

theorem triple [Finite Y] [Finite Z] [Finite W] (hq : 1 < q)
    (f : X → Y) (g : X → Z) (h : X → W)
    (hf : AtMost q Y r a) (hg : AtMost q Z t b) (hh : AtMost q W w c)
    (hi : ∀ x y, f x = f y → g x = g y → h x = h y → x = y) :
    AtMost q X (r+(t+w)) (a+(b+c)) := by
  refine inj (fun x => (f x,g x,h x)) ?_ (prod hq hf (prod hq hg hh))
  intro x y he
  simp only [Prod.mk.injEq] at he
  exact hi x y he.1 he.2.1 he.2.2

theorem pair [Finite Y] [Finite Z] (hq : 1 < q)
    (f : X → Y) (g : X → Z) (hf : AtMost q Y r a) (hg : AtMost q Z t b)
    (hi : ∀ x y, f x = f y → g x = g y → x = y) :
    AtMost q X (r+t) (a+b) := by
  refine inj (fun x => (f x,g x)) ?_ (prod hq hf hg)
  intro x y he
  exact hi x y (congrArg Prod.fst he) (congrArg Prod.snd he)

end AtMost
end
end HG.KNRS.Tetra
end KNRSMod71

-- Module 72: Projects.HG.KNRS.TripleRadical
section KNRSMod72
/-! # Two independent rank constraints once one form is fixed -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace AtRad
variable [Fintype K] [Fintype V] {X : Type} [Finite X] {R S T : Submodule K V}

def allowance (R : Submodule K V) (s : ℕ) : ℝ :=
  (tri (finrank K V-finrank K R) : ℝ) - tri s

theorem triple_bound (A : X → AtRad R) (B : X → AtRad S) (C : X → AtRad T)
    (hi : ∀ x y, A x = A y → B x = B y → C x = C y → x = y)
    {s t : ℕ} (hb : ∀ x, s ≤ (B x).excess (A x)) (hc : ∀ x, t ≤ (C x).excess (A x)) :
    AtMost (Fintype.card K) X (s+t) (allowance R 0 + (allowance S s + allowance T t)) := by
  have hp : 1 < Fintype.card K := Fintype.one_lt_card
  have ha : AtMost (Fintype.card K) (AtRad R) 0 (allowance R 0) := by
    rw [allowance,show tri 0 = 0 by decide,Nat.cast_zero,sub_zero]
    exact free_bound R
  rw [← Nat.zero_add (s+t)]
  apply AtMost.split hp A ha
  intro x
  let Y := {y // A y = A x}
  let b (y : Y) : {b : AtRad S // s ≤ b.excess (A x)} :=
    ⟨B y.val,by have hh := hb y.val; rw [y.property] at hh; exact hh⟩
  let c (y : Y) : {c : AtRad T // t ≤ c.excess (A x)} :=
    ⟨C y.val,by have hh := hc y.val; rw [y.property] at hh; exact hh⟩
  apply AtMost.pair hp b c (relative_bound (A x) s S) (relative_bound (A x) t T)
  intro y z h₁ h₂
  have he₁ := congrArg Subtype.val h₁
  have he₂ := congrArg Subtype.val h₂
  exact Subtype.ext (hi _ _ (y.property.trans z.property.symm) he₁ he₂)

end AtRad
end
end HG.KNRS.Tetra
end KNRSMod72

-- Module 73: Projects.HG.KNRS.FourProfile
section KNRSMod73
/-! # A pinned four-point pattern in the symmetric matrix chart -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four

structure Profile where
  u : ℕ
  spanDim : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  bc : ℕ
  ca : ℕ
  ab : ℕ
  t₁ : ℕ
  t₂ : ℕ
  t₃ : ℕ
  deriving DecidableEq

def Profile.rot (p : Profile) : Profile :=
  ⟨p.u,p.spanDim,p.b,p.c,p.a,p.ca,p.ab,p.bc,p.t₂,p.t₃,p.t₁⟩

abbrev rad (A : Sym K V) := LinearMap.ker A.val

abbrev core (R S T : Submodule K V) := R ⊓ S ⊓ T
abbrev hull (R S T : Submodule K V) := R ⊔ S ⊔ T

def excess (A B : Sym K V) := nullity (A-B) - finrank K ↥(rad A ⊓ rad B)

def pattern (A B C : Sym K V) : Profile :=
  ⟨finrank K (core (rad A) (rad B) (rad C)),finrank K (hull (rad A) (rad B) (rad C)),
    nullity A,nullity B,nullity C,finrank K ↥(rad B ⊓ rad C),finrank K ↥(rad C ⊓ rad A),
    finrank K ↥(rad A ⊓ rad B),excess B C,excess C A,excess A B⟩

theorem pattern_rotate (A B C : Sym K V) : pattern B C A = (pattern A B C).rot := by
  unfold pattern Profile.rot
  rw [show core (rad B) (rad C) (rad A) = core (rad A) (rad B) (rad C) by unfold core; ac_rfl,
    show hull (rad B) (rad C) (rad A) = hull (rad A) (rad B) (rad C) by unfold hull; ac_rfl]

theorem nullity_comm (A B : Sym K V) : nullity (A-B) = nullity (B-A) := by
  rw [← neg_sub B A]
  change finrank K (LinearMap.ker (-(B-A).val)) = _
  rw [LinearMap.ker_neg]
  rfl

theorem excess_comm (A B : Sym K V) : excess A B = excess B A := by
  rw [excess,excess,nullity_comm A B,inf_comm]

variable [Fintype V]

theorem excess_sum (A B : Sym K V) :
    excess A B + finrank K ↥(rad A ⊓ rad B) = nullity (A-B) :=
  AtRad.excess_add (R := rad A) (S := rad B) ⟨A,rfl⟩ ⟨B,rfl⟩

theorem excess_cap (A B : Sym K V) :
    excess A B + finrank K ↥(rad A ⊔ rad B) ≤ finrank K V := by
  have h := AtRad.excess_le (R := rad A) (S := rad B) ⟨A,rfl⟩ ⟨B,rfl⟩
  rw [add_comm]
  exact (Nat.add_le_add_left h _).trans_eq
    (Subspace.finrank_add_finrank_dualAnnihilator_eq (rad A ⊔ rad B))

theorem excess_dim (A B : Sym K V) : excess A B ≤ finrank K V :=
  (Nat.le_add_right _ _).trans (excess_cap A B)

def Profile.formExp (p : Profile) (D : ℕ) : ℝ :=
  tri (D-p.a) + (((tri (D-p.b) : ℝ) - tri p.t₃) +
    ((tri (D-p.c) : ℝ) - tri p.t₂))

end Four
end
end HG.KNRS.Tetra
end KNRSMod73

-- Module 74: Projects.HG.KNRS.SubspaceChoices
section KNRSMod74
/-! # Choosing a subspace between two previously specified subspaces -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

abbrev Slice (A B : Submodule K V) (s : ℕ) :=
  {S : Submodule K V // A ≤ S ∧ S ≤ B ∧ finrank K S = s}

def spaceExp (a s b : ℕ) : ℝ := ((s:ℝ)-a) * ((b:ℝ)-s)

variable [Fintype V] [Fintype K]

theorem slice_bound (A B : Submodule K V) (s : ℕ) :
    AtMost (Fintype.card K) (Slice A B s) (finrank K V)
      (spaceExp (finrank K A) s (finrank K B)) := by
  cases isEmpty_or_nonempty (Slice A B s) with
  | inl _ => exact AtMost.empty Fintype.one_lt_card
  | inr h =>
    obtain ⟨S⟩ := h
    have ha := (Submodule.finrank_mono S.property.1).trans_eq S.property.2.2
    have hb := S.property.2.2.symm.trans_le (Submodule.finrank_mono S.property.2.1)
    have hh := AtMost.interval (S := fun S : Slice A B s => S.val)
      Subtype.val_injective (fun S => S.property.1) (fun S => S.property.2.1)
      (fun S => S.property.2.2)
    rw [Nat.cast_mul,Nat.cast_sub ha,Nat.cast_sub hb] at hh
    exact AtMost.mono Fintype.one_lt_card hh
      ((Nat.sub_le _ _).trans (hb.trans B.finrank_le)) le_rfl

theorem choose_space {X : Type} [Finite X] {r : ℕ} {e : ℝ}
    (A B : Submodule K V) (f : X → Submodule K V) {s : ℕ}
    (bounds : ∀ x, A ≤ f x ∧ f x ≤ B ∧ finrank K (f x) = s)
    (rest : ∀ x, AtMost (Fintype.card K) {y // f y = f x} r e) :
    AtMost (Fintype.card K) X (finrank K V + r)
      (spaceExp (finrank K A) s (finrank K B) + e) := by
  let F (x : X) : Slice A B s := ⟨f x,bounds x⟩
  apply AtMost.split Fintype.one_lt_card F (slice_bound A B s)
  intro x
  let g (y : {y // F y = F x}) : {y // f y = f x} :=
    ⟨y.val,congrArg Subtype.val y.property⟩
  refine AtMost.inj g ?_ (rest x)
  intro y z he
  have hu := congrArg Subtype.val he
  exact Subtype.ext hu

theorem choose_three {X : Type} [Finite X] {r : ℕ} {e : ℝ}
    (A B C D : Submodule K V) (f g h : X → Submodule K V) {a b c : ℕ}
    (hf : ∀ x, A ≤ f x ∧ f x ≤ D ∧ finrank K (f x) = a)
    (hg : ∀ x, B ≤ g x ∧ g x ≤ D ∧ finrank K (g x) = b)
    (hh : ∀ x, C ≤ h x ∧ h x ≤ D ∧ finrank K (h x) = c)
    (rest : ∀ x, AtMost (Fintype.card K)
      {y // f y = f x ∧ g y = g x ∧ h y = h x} r e) :
    AtMost (Fintype.card K) X (3 * finrank K V + r)
      (spaceExp (finrank K A) a (finrank K D) +
        spaceExp (finrank K B) b (finrank K D) + spaceExp (finrank K C) c (finrank K D) + e) := by
  let F (x : X) : Slice A D a × Slice B D b × Slice C D c :=
    (⟨f x,hf x⟩,⟨g x,hg x⟩,⟨h x,hh x⟩)
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hu := AtMost.prod hq (slice_bound A D a)
    (AtMost.prod hq (slice_bound B D b) (slice_bound C D c))
  rw [← Nat.add_assoc,show finrank K V + finrank K V + finrank K V = 3 * finrank K V by omega,
    ← add_assoc] at hu
  apply AtMost.split hq F hu
  intro x
  let G (y : {y // F y = F x}) : {y // f y = f x ∧ g y = g x ∧ h y = h x} :=
    ⟨y.val,by
      have he := y.property
      simpa only [F,Prod.mk.injEq,Subtype.mk.injEq] using he⟩
  refine AtMost.inj G ?_ (rest x)
  intro y z he
  have hv := congrArg Subtype.val he
  exact Subtype.ext hv

end
end HG.KNRS.Tetra
end KNRSMod74

-- Module 75: Projects.HG.KNRS.Position
section KNRSMod75
/-! # Subspace choices for the three radicals and their intersections -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four

structure Position (p : Profile) (R S T : Submodule K V) : Prop where
  core_dim : finrank K (core R S T) = p.u
  hull_dim : finrank K (hull R S T) = p.spanDim
  dim_a : finrank K R = p.a
  dim_b : finrank K S = p.b
  dim_c : finrank K T = p.c
  dim_bc : finrank K ↥(S ⊓ T) = p.bc
  dim_ca : finrank K ↥(T ⊓ R) = p.ca
  dim_ab : finrank K ↥(R ⊓ S) = p.ab

theorem position_of_pattern (A B C : Sym K V) :
    Position (pattern A B C) (rad A) (rad B) (rad C) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

variable {R S T : Submodule K V} {p : Profile}

theorem Position.rot (h : Position p R S T) : Position p.rot S T R := by
  refine ⟨?_,?_,h.dim_b,h.dim_c,h.dim_a,h.dim_ca,h.dim_ab,h.dim_bc⟩
  · rw [show core S T R = core R S T by unfold core; ac_rfl]
    exact h.core_dim
  · rw [show hull S T R = hull R S T by unfold hull; ac_rfl]
    exact h.hull_dim

theorem Position.pair_dim [FiniteDimensional K V] (h : Position p R S T) :
    finrank K ↥((T ⊓ R) ⊔ (R ⊓ S)) = p.ca + p.ab - p.u := by
  have he := Submodule.finrank_sup_add_finrank_inf_eq (T ⊓ R) (R ⊓ S)
  have h0 : (T ⊓ R) ⊓ (R ⊓ S) = core R S T := by
    rw [← inf_assoc,inf_assoc T R R,inf_idem]
    unfold core
    ac_rfl
  rw [h0,h.core_dim,h.dim_ca,h.dim_ab] at he
  exact Nat.eq_sub_of_add_eq he

def Profile.lastExp (p : Profile) : ℝ :=
  spaceExp (p.ca+p.ab-p.u) p.a p.spanDim + spaceExp (p.ab+p.bc-p.u) p.b p.spanDim +
    spaceExp (p.bc+p.ca-p.u) p.c p.spanDim

def Profile.pairExp (p : Profile) : ℝ :=
  spaceExp p.u p.bc p.spanDim + spaceExp p.u p.ca p.spanDim + spaceExp p.u p.ab p.spanDim

def Profile.positionExp (p : Profile) (D : ℕ) : ℝ :=
  spaceExp 0 p.u D + (spaceExp p.u p.spanDim D + (p.pairExp + p.lastExp))

variable [Fintype V] [Fintype K] {X : Type} [Finite X] {e : ℝ} {n : ℕ}

theorem position_last (A B C : X → Submodule K V)
    (hp : ∀ x, Position p (A x) (B x) (C x))
    (hs : ∀ x y, hull (A x) (B x) (C x) = hull (A y) (B y) (C y))
    (hbc : ∀ x y, B x ⊓ C x = B y ⊓ C y)
    (hca : ∀ x y, C x ⊓ A x = C y ⊓ A y)
    (hab : ∀ x y, A x ⊓ B x = A y ⊓ B y)
    (endBound : ∀ x, AtMost (Fintype.card K)
      {y // A y = A x ∧ B y = B x ∧ C y = C x} n e) :
    AtMost (Fintype.card K) X (3 * finrank K V + n) (p.lastExp + e) := by
  cases isEmpty_or_nonempty X with
  | inl _ => exact AtMost.empty Fintype.one_lt_card
  | inr h =>
    obtain ⟨o⟩ := h
    let L := hull (A o) (B o) (C o)
    let U := B o ⊓ C o
    let V' := C o ⊓ A o
    let W := A o ⊓ B o
    have ha (x : X) : V' ⊔ W ≤ A x ∧ A x ≤ L ∧ finrank K (A x) = p.a := by
      unfold V' W L
      rw [hca o x,hab o x,hs o x]
      exact ⟨sup_le inf_le_right inf_le_left,le_sup_left.trans le_sup_left,(hp x).dim_a⟩
    have hb (x : X) : W ⊔ U ≤ B x ∧ B x ≤ L ∧ finrank K (B x) = p.b := by
      unfold W U L
      rw [hab o x,hbc o x,hs o x]
      exact ⟨sup_le inf_le_right inf_le_left,le_sup_right.trans le_sup_left,(hp x).dim_b⟩
    have hc (x : X) : U ⊔ V' ≤ C x ∧ C x ≤ L ∧ finrank K (C x) = p.c := by
      unfold U V' L
      rw [hbc o x,hca o x,hs o x]
      exact ⟨sup_le inf_le_right inf_le_left,le_sup_right,(hp x).dim_c⟩
    have hu := choose_three _ _ _ _ A B C ha hb hc endBound
    unfold U V' W L at hu
    rw [(hp o).pair_dim,(hp o).rot.pair_dim,(hp o).rot.rot.pair_dim,(hp o).hull_dim] at hu
    exact hu

end Four
end
end HG.KNRS.Tetra
end KNRSMod75

-- Module 76: Projects.HG.KNRS.Feasible
section KNRSMod76
/-! # Dimension constraints in the pinned matrix chart -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four

structure Feasible (p : Profile) (D : ℕ) : Prop where
  core_bc : p.u ≤ p.bc
  core_ca : p.u ≤ p.ca
  core_ab : p.u ≤ p.ab
  hull_le : p.spanDim ≤ D
  balance : p.spanDim + p.ab + p.bc + p.ca ≤ p.a + p.b + p.c + p.u
  sum_bc : p.b + p.c ≤ p.spanDim + p.bc
  sum_ca : p.c + p.a ≤ p.spanDim + p.ca
  sum_ab : p.a + p.b ≤ p.spanDim + p.ab
  cap_bc : p.t₁ + p.b + p.c ≤ D + p.bc
  cap_ca : p.t₂ + p.c + p.a ≤ D + p.ca
  cap_ab : p.t₃ + p.a + p.b ≤ D + p.ab

variable {R S T : Submodule K V} {p : Profile} [FiniteDimensional K V]

theorem Position.sum_bc (h : Position p R S T) : p.b + p.c ≤ p.spanDim + p.bc := by
  rw [← h.dim_b,← h.dim_c,← h.hull_dim,← h.dim_bc,← Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.add_le_add (Submodule.finrank_mono
    (sup_le (le_sup_right.trans le_sup_left) le_sup_right)) le_rfl

theorem Position.balance (h : Position p R S T) :
    p.spanDim + p.ab + p.bc + p.ca ≤ p.a + p.b + p.c + p.u := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq S T
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq R (S ⊔ T)
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (T ⊓ R) (R ⊓ S)
  have hh : R ⊔ (S ⊔ T) = hull R S T := (sup_assoc _ _ _).symm
  have hc : (T ⊓ R) ⊓ (R ⊓ S) = core R S T := by
    rw [← inf_assoc,inf_assoc T R R,inf_idem]
    unfold core
    ac_rfl
  have hl : (T ⊓ R) ⊔ (R ⊓ S) ≤ R ⊓ (S ⊔ T) :=
    sup_le (le_inf inf_le_right (inf_le_left.trans le_sup_right))
      (le_inf inf_le_left (inf_le_right.trans le_sup_left))
  have h4 := Submodule.finrank_mono hl
  rw [h.dim_bc,h.dim_b,h.dim_c] at h1
  rw [hh,h.hull_dim,h.dim_a] at h2
  rw [hc,h.core_dim,h.dim_ca,h.dim_ab] at h3
  omega

omit [FiniteDimensional K V] in
theorem pair_cap [Fintype V] (A B : Sym K V) :
    excess A B + nullity A + nullity B ≤ finrank K V + finrank K ↥(rad A ⊓ rad B) := by
  have h1 := excess_cap A B
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (rad A) (rad B)
  unfold nullity
  unfold rad at *
  omega

omit [FiniteDimensional K V] in
theorem pattern_feasible [Fintype V] (A B C : Sym K V) :
    Feasible (pattern A B C) (finrank K V) := by
  have h := position_of_pattern A B C
  exact ⟨Submodule.finrank_mono (le_inf (inf_le_left.trans inf_le_right) inf_le_right),
    Submodule.finrank_mono (le_inf inf_le_right (inf_le_left.trans inf_le_left)),
    Submodule.finrank_mono inf_le_left,(hull (rad A) (rad B) (rad C)).finrank_le,
    h.balance,h.sum_bc,h.rot.sum_bc,h.rot.rot.sum_bc,pair_cap B C,pair_cap C A,pair_cap A B⟩

end Four
end
end HG.KNRS.Tetra
end KNRSMod76

-- Module 77: Projects.HG.KNRS.Shape
section KNRSMod77
/-! # Nonnegative parameters for the rank distances -/

namespace HG.KNRS.Tetra.Four

structure Shape where
  u : ℕ
  v : ℕ
  w : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  i : ℕ
  j : ℕ
  k : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  deriving DecidableEq

def Profile.shape (p : Profile) (D : ℕ) : Shape where
  u := p.u
  v := D - p.spanDim
  w := p.a+p.b+p.c+p.u - (p.spanDim+p.ab+p.bc+p.ca)
  a := p.bc - p.u
  b := p.ca - p.u
  c := p.ab - p.u
  i := p.spanDim + p.bc - (p.b+p.c)
  j := p.spanDim + p.ca - (p.c+p.a)
  k := p.spanDim + p.ab - (p.a+p.b)
  x := D + p.bc - (p.b+p.c+p.t₁)
  y := D + p.ca - (p.c+p.a+p.t₂)
  z := D + p.ab - (p.a+p.b+p.t₃)

namespace Shape

def d (s : Shape) := s.a+s.b+s.c+s.i+s.j+s.k+s.v+2*s.w
def size (s : Shape) := s.u+s.d
def Valid (s : Shape) := s.x ≤ s.v+s.i ∧ s.y ≤ s.v+s.j ∧ s.z ≤ s.v+s.k

def data (s : Shape) : Profile where
  u := s.u
  spanDim := s.u+s.a+s.b+s.c+s.i+s.j+s.k+2*s.w
  a := s.u+s.b+s.c+s.w+s.i
  b := s.u+s.c+s.a+s.w+s.j
  c := s.u+s.a+s.b+s.w+s.k
  bc := s.u+s.a
  ca := s.u+s.b
  ab := s.u+s.c
  t₁ := s.v+s.i-s.x
  t₂ := s.v+s.j-s.y
  t₃ := s.v+s.k-s.z

def rot (s : Shape) : Shape :=
  ⟨s.u,s.v,s.w,s.b,s.c,s.a,s.j,s.k,s.i,s.y,s.z,s.x⟩

theorem rot_data (s : Shape) : s.rot.data = s.data.rot := by
  unfold data rot Profile.rot
  simp only
  congr 1
  omega

theorem rot_d (s : Shape) : s.rot.d = s.d := by
  unfold rot d
  simp only
  omega

theorem rot_size (s : Shape) : s.rot.size = s.size := by rw [size,rot_d]; rfl

theorem Valid.rot {s : Shape} (h : s.Valid) : s.rot.Valid := ⟨h.2.1,h.2.2,h.1⟩

end Shape

namespace Feasible
variable {p : Profile} {D : ℕ}

theorem valid (h : Feasible p D) : (p.shape D).Valid := by
  obtain ⟨_,_,_,h4,_,h6,h7,h8,h9,h10,h11⟩ := h
  simp only [Shape.Valid,Profile.shape]
  exact ⟨by omega,by omega,by omega⟩

theorem size_eq (h : Feasible p D) : (p.shape D).size = D := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,_,_,_⟩ := h
  simp only [Shape.size,Shape.d,Profile.shape]
  omega

theorem data_eq (h : Feasible p D) : (p.shape D).data = p := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩ := h
  cases p
  simp only [Shape.data, Profile.shape] at *
  congr 1 <;> omega

end Feasible
end HG.KNRS.Tetra.Four
end KNRSMod77

-- Module 78: Projects.HG.KNRS.FormStage
section KNRSMod78
/-! # Four-point pattern counts after the three radicals have been chosen -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four
variable [Fintype K] [Fintype V] {X : Type} [Finite X] {p : Profile}

theorem fixed_radicals (A B C : X → Sym K V)
    (hi : ∀ x y, A x = A y → B x = B y → C x = C y → x = y)
    (hp : ∀ x, pattern (A x) (B x) (C x) = p)
    (ha : ∀ x y, rad (A x) = rad (A y)) (hb : ∀ x y, rad (B x) = rad (B y))
    (hc : ∀ x y, rad (C x) = rad (C y)) :
    AtMost (Fintype.card K) X (2 * finrank K V) (p.formExp (finrank K V)) := by
  cases isEmpty_or_nonempty X with
  | inl _ => exact AtMost.empty Fintype.one_lt_card
  | inr h =>
    obtain ⟨o⟩ := h
    let a (x : X) : AtRad (rad (A o)) := ⟨A x,ha x o⟩
    let b (x : X) : AtRad (rad (B o)) := ⟨B x,hb x o⟩
    let c (x : X) : AtRad (rad (C o)) := ⟨C x,hc x o⟩
    have h1 (x : X) : p.t₃ ≤ (b x).excess (a x) := by
      change _ ≤ nullity (B x-A x) - finrank K ↥(rad (B o) ⊓ rad (A o))
      rw [hb o x,ha o x,← hp x]
      exact (excess_comm (A x) (B x)).le
    have h2 (x : X) : p.t₂ ≤ (c x).excess (a x) := by
      change _ ≤ nullity (C x-A x) - finrank K ↥(rad (C o) ⊓ rad (A o))
      rw [hc o x,ha o x,← hp x]
      exact le_rfl
    have hu := AtRad.triple_bound a b c (fun x y h₁ h₂ h₃ =>
      hi x y (congrArg Subtype.val h₁) (congrArg Subtype.val h₂) (congrArg Subtype.val h₃))
      h1 h2
    refine AtMost.mono Fintype.one_lt_card hu ?_ ?_
    · rw [← hp o,two_mul]
      exact Nat.add_le_add (excess_dim _ _) (excess_dim _ _)
    · rw [← hp o]
      simp only [AtRad.allowance,show tri 0 = 0 by decide,Nat.cast_zero,sub_zero]
      exact le_rfl

end Four
end
end HG.KNRS.Tetra
end KNRSMod78

-- Module 79: Projects.HG.KNRS.FixedPattern
section KNRSMod79
/-! # Families of pinned triples of a fixed pattern -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four
structure Batch (K V : Type) [Field K] [AddCommGroup V] [Module K V]
    (p : Profile) (X : Type) where
  a : X → Sym K V
  b : X → Sym K V
  c : X → Sym K V
  inj : ∀ x y, a x = a y → b x = b y → c x = c y → x = y
  pat : ∀ x, pattern (a x) (b x) (c x) = p

namespace Batch
variable {p : Profile} {X : Type} (L : Batch K V p X)

abbrev R (x : X) := rad (L.a x)
abbrev S (x : X) := rad (L.b x)
abbrev T (x : X) := rad (L.c x)
abbrev U (x : X) := core (L.R x) (L.S x) (L.T x)
abbrev H (x : X) := hull (L.R x) (L.S x) (L.T x)
abbrev P (x : X) := L.S x ⊓ L.T x
abbrev Q (x : X) := L.T x ⊓ L.R x
abbrev J (x : X) := L.R x ⊓ L.S x

def rot : Batch K V p.rot X where
  a := L.b
  b := L.c
  c := L.a
  inj x y h₁ h₂ h₃ := L.inj x y h₃ h₁ h₂
  pat x := (pattern_rotate _ _ _).trans (congrArg Profile.rot (L.pat x))

def restrict (f : X → Prop) : Batch K V p {x // f x} where
  a x := L.a x.val
  b x := L.b x.val
  c x := L.c x.val
  inj x y ha hb hc := Subtype.ext (L.inj x.val y.val ha hb hc)
  pat x := L.pat x.val

theorem position (x : X) : Position p (L.R x) (L.S x) (L.T x) := by
  have h := position_of_pattern (L.a x) (L.b x) (L.c x)
  rw [L.pat] at h
  exact h

variable [Fintype K] [Fintype V] [Finite X]

theorem forms (h₁ : ∀ x y, L.R x = L.R y) (h₂ : ∀ x y, L.S x = L.S y)
    (h₃ : ∀ x y, L.T x = L.T y) :
    AtMost (Fintype.card K) X (2*(finrank K V)) (p.formExp (finrank K V)) :=
  fixed_radicals L.a L.b L.c L.inj L.pat h₁ h₂ h₃

theorem after_pairs (hs : ∀ x y, L.H x = L.H y)
    (h₁ : ∀ x y, L.P x = L.P y) (h₂ : ∀ x y, L.Q x = L.Q y)
    (h₃ : ∀ x y, L.J x = L.J y) :
    AtMost (Fintype.card K) X (5*(finrank K V)) (p.lastExp + p.formExp (finrank K V)) := by
  rw [show 5*(finrank K V) = 3*(finrank K V)+2*(finrank K V) by omega]
  apply position_last L.R L.S L.T L.position hs h₁ h₂ h₃
  intro x
  exact (L.restrict (fun y => L.R y = L.R x ∧ L.S y = L.S x ∧ L.T y = L.T x)).forms
    (fun y z => y.property.1.trans z.property.1.symm)
    (fun y z => y.property.2.1.trans z.property.2.1.symm)
    (fun y z => y.property.2.2.trans z.property.2.2.symm)

theorem after_hull (hu : ∀ x y, L.U x = L.U y) (hs : ∀ x y, L.H x = L.H y) :
    AtMost (Fintype.card K) X (8*(finrank K V)) (p.pairExp + (p.lastExp + p.formExp (finrank K V))) := by
  cases isEmpty_or_nonempty X with
  | inl _ => exact AtMost.empty Fintype.one_lt_card
  | inr h =>
    obtain ⟨o⟩ := h
    have h₁ (x : X) : L.U o ≤ L.P x ∧ L.P x ≤ L.H o ∧ finrank K (L.P x) = p.bc := by
      rw [hu o x,hs o x]
      exact ⟨le_inf (inf_le_left.trans inf_le_right) inf_le_right,
        inf_le_right.trans le_sup_right,(L.position x).dim_bc⟩
    have h₂ (x : X) : L.U o ≤ L.Q x ∧ L.Q x ≤ L.H o ∧ finrank K (L.Q x) = p.ca := by
      rw [hu o x,hs o x]
      exact ⟨le_inf inf_le_right (inf_le_left.trans inf_le_left),
        inf_le_left.trans le_sup_right,(L.position x).dim_ca⟩
    have h₃ (x : X) : L.U o ≤ L.J x ∧ L.J x ≤ L.H o ∧ finrank K (L.J x) = p.ab := by
      rw [hu o x,hs o x]
      exact ⟨inf_le_left,inf_le_left.trans (le_sup_left.trans le_sup_left),(L.position x).dim_ab⟩
    have he (x : X) := (L.restrict (fun y => L.P y = L.P x ∧ L.Q y = L.Q x ∧
      L.J y = L.J x)).after_pairs (fun y z => hs y.val z.val)
        (fun y z => y.property.1.trans z.property.1.symm)
        (fun y z => y.property.2.1.trans z.property.2.1.symm)
        (fun y z => y.property.2.2.trans z.property.2.2.symm)
    have hf := choose_three _ _ _ _ L.P L.Q L.J h₁ h₂ h₃ he
    have hU : finrank K (L.U o) = p.u := (L.position o).core_dim
    have hH : finrank K (L.H o) = p.spanDim := (L.position o).hull_dim
    rw [hU,hH,show 3*(finrank K V)+5*(finrank K V) = 8*(finrank K V) by omega] at hf
    exact hf

end Batch
end Four
end
end HG.KNRS.Tetra
end KNRSMod79

-- Module 80: Projects.HG.KNRS.PatternBound
section KNRSMod80
/-! # A joint count with one freely chosen inverse form -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four

def Profile.countExp (p : Profile) (D : ℕ) : ℝ :=
  p.positionExp D + p.formExp D

def Profile.best (p : Profile) (D : ℕ) : ℝ :=
  min (p.countExp D) (min (p.rot.countExp D) (p.rot.rot.countExp D))

namespace Batch
variable {p : Profile} {X : Type} (L : Batch K V p X)
variable [Fintype K] [Fintype V] [Finite X]

theorem after_core (hu : ∀ x y, L.U x = L.U y) :
    AtMost (Fintype.card K) X (9*(finrank K V)) (spaceExp p.u p.spanDim (finrank K V) +
      (p.pairExp + (p.lastExp + p.formExp (finrank K V)))) := by
  cases isEmpty_or_nonempty X with
  | inl _ => exact AtMost.empty Fintype.one_lt_card
  | inr h =>
    obtain ⟨o⟩ := h
    have h₁ (x : X) : L.U o ≤ L.H x ∧ L.H x ≤ ⊤ ∧ finrank K (L.H x) = p.spanDim := by
      rw [hu o x]
      exact ⟨inf_le_right.trans le_sup_right,le_top,(L.position x).hull_dim⟩
    have he (x : X) := (L.restrict (fun y => L.H y = L.H x)).after_hull
      (fun y z => hu y.val z.val) (fun y z => y.property.trans z.property.symm)
    have hf := choose_space _ _ L.H h₁ he
    have hU : finrank K (L.U o) = p.u := (L.position o).core_dim
    rw [hU,finrank_top,show (finrank K V)+8*(finrank K V) = 9*(finrank K V) by omega] at hf
    exact hf

include L in
theorem upper : AtMost (Fintype.card K) X (10*(finrank K V)) (p.countExp (finrank K V)) := by
  have h₁ (x : X) : ⊥ ≤ L.U x ∧ L.U x ≤ ⊤ ∧ finrank K (L.U x) = p.u :=
    ⟨bot_le,le_top,(L.position x).core_dim⟩
  have he (x : X) := (L.restrict (fun y => L.U y = L.U x)).after_core
    (fun y z => y.property.trans z.property.symm)
  have hf := choose_space _ _ L.U h₁ he
  rw [finrank_bot,finrank_top,show (finrank K V)+9*(finrank K V) = 10*(finrank K V) by omega] at hf
  simpa only [Profile.countExp,Profile.positionExp,add_assoc] using hf

include L in
theorem best_upper : AtMost (Fintype.card K) X (10*(finrank K V)) (p.best (finrank K V)) := by
  unfold Profile.best
  rcases le_total (p.rot.countExp (finrank K V)) (p.rot.rot.countExp (finrank K V)) with h|h
  · rw [min_eq_left h]
    rcases le_total (p.countExp (finrank K V)) (p.rot.countExp (finrank K V)) with h'|h'
    · rw [min_eq_left h']; exact L.upper
    · rw [min_eq_right h']; exact L.rot.upper
  · rw [min_eq_right h]
    rcases le_total (p.countExp (finrank K V)) (p.rot.rot.countExp (finrank K V)) with h'|h'
    · rw [min_eq_left h']; exact L.upper
    · rw [min_eq_right h']; exact L.rot.rot.upper

end Batch
end Four
end
end HG.KNRS.Tetra
end KNRSMod80

-- Module 81: Projects.HG.KNRS.BoundarySaving
section KNRSMod81
/-! # A sum-of-squares identity at a boundary weight

In the matrix chart we can keep the same pattern for the equal and
boundary weights. The two charged inverse forms correspond to the two
opposite-edge pairs of weight one half.
-/

namespace HG.KNRS.Tetra.Four
noncomputable section

theorem tri_real (n : ℕ) : (tri n : ℝ) = (n:ℝ)*(n+1)/2 := by
  have h : (2:ℝ) * tri n = (n:ℝ)*(n+1) := by exact_mod_cast twice_tri n
  linarith

def Profile.pairSum (p : Profile) (D : ℕ) : ℝ :=
  (D:ℝ) - p.a + ((D:ℝ) - p.bc - p.t₁)

def Profile.boundary (p : Profile) (D : ℕ) : ℝ :=
  (D:ℝ) * (p.rot.pairSum D + p.rot.rot.pairSum D) / 2

namespace Shape
variable {s : Shape}

def mainTerm (s : Shape) : ℝ :=
  ((s.a:ℝ)^2 + (s.b:ℝ)^2 + (s.c:ℝ)^2)/2 + (s.v:ℝ)^2/4 +
  3*(s.w:ℝ)^2/2 + (s.i:ℝ)^2 +
  (s.u:ℝ)*(s.w + (s.i:ℝ) + ((s.y:ℝ)+s.z)/2)

def remainderTerm (s : Shape) : ℝ :=
  ((s.j:ℝ)-s.k)^2/4 +
  ((2*(s.y:ℝ)-s.v-s.j+s.k)^2+(2*(s.z:ℝ)-s.v-s.k+s.j)^2)/8 +
  ((s.a:ℝ)+s.b+s.c)*(s.w + (s.i:ℝ) + ((s.y:ℝ)+s.z)/2) +
  2*(s.w:ℝ)*s.i + (2*(s.w:ℝ)+s.i)*((s.y:ℝ)+s.z)/2

def loss (s : Shape) : ℝ :=
  ((s.a:ℝ)+s.b+s.c+s.i+s.j+s.k+s.i+3*s.w+s.v+s.y+s.z)/2

set_option maxHeartbeats 2400000 in
theorem boundary_identity (h : s.Valid) :
    s.data.boundary s.size - s.data.countExp s.size = s.mainTerm + s.remainderTerm - s.loss := by
  have h₁ : s.data.a ≤ s.size := by simp only [data,size,d]; omega
  have h₂ : s.data.b ≤ s.size := by simp only [data,size,d]; omega
  have h₃ : s.data.c ≤ s.size := by simp only [data,size,d]; omega
  have h₄ : s.data.u ≤ s.data.ca + s.data.ab := by simp only [data]; omega
  have h₅ : s.data.u ≤ s.data.ab + s.data.bc := by simp only [data]; omega
  have h₆ : s.data.u ≤ s.data.bc + s.data.ca := by simp only [data]; omega
  simp only [Profile.boundary,Profile.pairSum,Profile.rot,Profile.countExp,Profile.positionExp,
    Profile.formExp,Profile.pairExp,Profile.lastExp,spaceExp,tri_real,
    Nat.cast_sub h₁,Nat.cast_sub h₂,Nat.cast_sub h₃,Nat.cast_sub h₄,Nat.cast_sub h₅,Nat.cast_sub h₆]
  simp only [data,size,d,mainTerm,remainderTerm,loss,Nat.cast_sub h.2.1,Nat.cast_sub h.2.2,
    Nat.cast_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

def gain (s : Shape) : ℝ :=
  ((s.a:ℝ)^2+(s.i:ℝ)^2+(s.v:ℝ)^2+(s.w:ℝ)^2)/4 +
    (s.u:ℝ)*((s.w:ℝ)+s.i+s.y/2)

theorem gain_nonneg (s : Shape) : 0 ≤ s.gain := by unfold gain; positivity

theorem gain_le (s : Shape) : s.gain ≤ s.mainTerm := by
  unfold gain mainTerm
  linarith [sq_nonneg (s.a:ℝ),sq_nonneg (s.b:ℝ),sq_nonneg (s.c:ℝ),sq_nonneg (s.w:ℝ),
    sq_nonneg (s.i:ℝ),mul_nonneg (Nat.cast_nonneg (α := ℝ) s.u) (Nat.cast_nonneg s.z)]

theorem loss_le (h : s.Valid) : s.loss ≤ 2*(s.d:ℝ) := by
  have h₁ : (s.y:ℝ) ≤ s.v + (s.j:ℝ) := by exact_mod_cast h.2.1
  have h₂ : (s.z:ℝ) ≤ s.v + (s.k:ℝ) := by exact_mod_cast h.2.2
  unfold loss d
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) s.a,Nat.cast_nonneg (α := ℝ) s.b,
    Nat.cast_nonneg (α := ℝ) s.c,Nat.cast_nonneg (α := ℝ) s.i,Nat.cast_nonneg (α := ℝ) s.j,
    Nat.cast_nonneg (α := ℝ) s.k,Nat.cast_nonneg (α := ℝ) s.v,Nat.cast_nonneg (α := ℝ) s.w]

theorem boundary_saving (h : s.Valid) :
    s.gain - 2*(s.d:ℝ) ≤ s.data.boundary s.size - s.data.countExp s.size := by
  rw [boundary_identity h]
  have hr : 0 ≤ s.remainderTerm := by unfold remainderTerm; positivity
  linarith [gain_le s,loss_le h]

end Shape
end
end HG.KNRS.Tetra.Four
end KNRSMod81

-- Module 82: Projects.HG.KNRS.TriangleWeights
section KNRSMod82
/-! # The three boundary weights span all strict triangle weights -/

namespace HG.KNRS.Tetra.Four
noncomputable section

structure Weights where
  a : ℝ
  b : ℝ
  c : ℝ
  total : a+b+c = 1
  short_a : 2*a < 1
  short_b : 2*b < 1
  short_c : 2*c < 1

namespace Weights

variable (l : Weights)

def price (p : Profile) (D : ℕ) :=
  (D:ℝ)*(l.a*p.pairSum D + l.b*p.rot.pairSum D + l.c*p.rot.rot.pairSum D)

def slack := min (1-2*l.a) (min (1-2*l.b) (1-2*l.c))

theorem slack_pos : 0 < l.slack :=
  lt_min (sub_pos.mpr l.short_a) (lt_min (sub_pos.mpr l.short_b) (sub_pos.mpr l.short_c))

theorem convex (p : Profile) (D : ℕ) (e : ℝ) :
    l.price p D - e = (1-2*l.a)*(p.boundary D-e) +
      (1-2*l.b)*(p.rot.boundary D-e) + (1-2*l.c)*(p.rot.rot.boundary D-e) := by
  have hc : l.c = 1-l.a-l.b := by linarith [l.total]
  have hr : p.rot.rot.rot = p := rfl
  rw [price,Profile.boundary,Profile.boundary,Profile.boundary,hr,hc]
  ring

theorem weighted_gain {p : Profile} {D : ℕ} {g₁ g₂ g₃ z : ℝ}
    (ha : g₁ - z ≤ p.boundary D - p.countExp D)
    (hb : g₂ - z ≤ p.rot.boundary D - p.rot.countExp D)
    (hc : g₃ - z ≤ p.rot.rot.boundary D - p.rot.rot.countExp D)
    (h₁ : 0 ≤ g₁) (h₂ : 0 ≤ g₂) (h₃ : 0 ≤ g₃) :
    l.slack*(g₁+g₂+g₃) - z ≤ l.price p D - p.best D := by
  have hm₁ : l.slack ≤ 1-2*l.a := min_le_left _ _
  have hm₂ : l.slack ≤ 1-2*l.b := min_le_of_right_le (min_le_left _ _)
  have hm₃ : l.slack ≤ 1-2*l.c := min_le_of_right_le (min_le_right _ _)
  have hu₁ : p.best D ≤ p.countExp D := min_le_left _ _
  have hu₂ : p.best D ≤ p.rot.countExp D := min_le_of_right_le (min_le_left _ _)
  have hu₃ : p.best D ≤ p.rot.rot.countExp D := min_le_of_right_le (min_le_right _ _)
  rw [l.convex]
  have hsum : (1-2*l.a)+(1-2*l.b)+(1-2*l.c) = 1 := by linarith [l.total]
  linarith only [congrArg (· * z) hsum,
    mul_le_mul_of_nonneg_left (ha.trans (sub_le_sub_left hu₁ _)) (sub_pos.mpr l.short_a).le,
    mul_le_mul_of_nonneg_left (hb.trans (sub_le_sub_left hu₂ _)) (sub_pos.mpr l.short_b).le,
    mul_le_mul_of_nonneg_left (hc.trans (sub_le_sub_left hu₃ _)) (sub_pos.mpr l.short_c).le,
    mul_le_mul_of_nonneg_right hm₁ h₁, mul_le_mul_of_nonneg_right hm₂ h₂,
    mul_le_mul_of_nonneg_right hm₃ h₃]

theorem three_gains {s : Shape} (h : s.Valid) :
    l.slack*(s.gain+s.rot.gain+s.rot.rot.gain) - 2*s.d ≤
      l.price s.data s.size - s.data.best s.size := by
  have h₂ := Shape.boundary_saving h.rot
  have h₃ := Shape.boundary_saving h.rot.rot
  simp only [Shape.rot_data,Shape.rot_d,Shape.rot_size] at h₂ h₃
  exact l.weighted_gain (Shape.boundary_saving h) h₂ h₃
    s.gain_nonneg s.rot.gain_nonneg s.rot.rot.gain_nonneg

end Weights
end
end HG.KNRS.Tetra.Four
end KNRSMod82

-- Module 83: Projects.HG.KNRS.Savings
section KNRSMod83
/-! # Only centred configurations can have a nonvanishing contribution -/

namespace HG.KNRS.Tetra.Four
noncomputable section

namespace Shape

def noise (s : Shape) := s.w + s.i + s.j + s.k + s.x + s.y + s.z

private theorem square_bound (a b c i j k v w : ℝ) :
    (a+b+c+i+j+k+v+2*w)^2 ≤
      11*(a^2+b^2+c^2+i^2+j^2+k^2+v^2+w^2) := by
  let r := a+b+c+i+j+k+v+2*w
  have h : 0 ≤ (11*a-r)^2+(11*b-r)^2+(11*c-r)^2+(11*i-r)^2+
      (11*j-r)^2+(11*k-r)^2+(11*v-r)^2+(11*w-2*r)^2 := by positivity
  unfold r at h
  linarith only [h]

theorem total_gain (s : Shape) :
    (s.d:ℝ)^2/44 + (s.u:ℝ)*s.noise/2 ≤ s.gain+s.rot.gain+s.rot.rot.gain := by
  have h := square_bound s.a s.b s.c s.i s.j s.k s.v s.w
  simp only [d,noise,gain,rot,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h, sq_nonneg (s.v:ℝ),sq_nonneg (s.w:ℝ),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) s.u) (Nat.cast_nonneg s.w),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) s.u) (Nat.cast_nonneg s.i),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) s.u) (Nat.cast_nonneg s.j),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) s.u) (Nat.cast_nonneg s.k)]

end Shape

namespace Weights
variable (l : Weights) {s : Shape}

theorem saving (h : s.Valid) :
    l.slack * ((s.d:ℝ)^2/44 + (s.u:ℝ)*s.noise/2) - 2*s.d ≤
      l.price s.data s.size - s.data.best s.size :=
  (sub_le_sub (mul_le_mul_of_nonneg_left s.total_gain l.slack_pos.le) le_rfl).trans
    (l.three_gains h)

def threshold := 88 / l.slack + 352 / l.slack ^ 2

theorem centred (h : s.Valid) (hd : l.threshold < s.size)
    (hbad : l.price s.data s.size ≤ s.data.best s.size) : s.noise = 0 := by
  have hs := l.saving h
  have hs0 : 0 < l.slack := l.slack_pos
  have ha : l.slack * (s.d:ℝ)^2 ≤ 88 * (s.d:ℝ) := by
    linarith [mul_nonneg hs0.le
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) s.u) (Nat.cast_nonneg s.noise))]
  have hb : (s.d:ℝ) ≤ 88 / l.slack := by
    rw [le_div_iff₀ hs0]
    rcases (Nat.cast_nonneg (α := ℝ) s.d).eq_or_lt with hz|hz
    · rw [← hz,zero_mul]; norm_num
    apply le_of_mul_le_mul_right _ hz
    linarith only [ha]
  by_contra hn
  have h1 : (1:ℝ) ≤ s.noise := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hu : l.slack * s.u ≤ 4 * (s.d:ℝ) := by
    linarith [mul_le_mul_of_nonneg_left h1
      (mul_nonneg hs0.le (Nat.cast_nonneg (α := ℝ) s.u)), mul_nonneg hs0.le (sq_nonneg (s.d:ℝ))]
  have hc : (s.u:ℝ) ≤ 352 / l.slack ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ hs0] at hb
    linarith [mul_le_mul_of_nonneg_right hu hs0.le]
  rw [threshold,Shape.size,Nat.cast_add] at hd
  linarith

end Weights
end
end HG.KNRS.Tetra.Four
end KNRSMod83

-- Module 84: Projects.HG.KNRS.CentredProfiles
section KNRSMod84
/-! # Exact cost of the centred types and identification of surviving dimensions -/

namespace HG.KNRS.Tetra.Four
noncomputable section

def central (u v a b c : ℕ) : Shape := ⟨u,v,0,a,b,c,0,0,0,0,0,0⟩

theorem central_of_noise {s : Shape} (h : s.noise = 0) :
    s = central s.u s.v s.a s.b s.c := by
  cases s
  simp only [Shape.noise] at h
  unfold central
  simp only
  congr 1 <;> omega

theorem central_rot (u v a b c : ℕ) :
    (central u v a b c).rot = central u v b c a := rfl

theorem central_pair (u v a b c : ℕ) :
    (central u v a b c).data.pairSum (central u v a b c).size =
      ((central u v a b c).d : ℝ) := by
  simp only [Profile.pairSum,Shape.data,Shape.size,Shape.d,central,Nat.sub_zero,
    Nat.cast_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

def pairs (n : ℕ) : ℝ := (n:ℝ)*((n:ℝ)-1)/2

theorem pairs_nonneg (n : ℕ) : 0 ≤ pairs n := by
  cases n with
  | zero => simp [pairs]
  | succ n => simp [pairs]; positivity

theorem pairs_pos {n : ℕ} (h : 1 < n) : 0 < pairs n := by
  have h' : (1:ℝ) < n := by exact_mod_cast h
  exact div_pos (mul_pos (by positivity) (sub_pos.mpr h')) (by norm_num)

theorem central_boundary {s : Shape} (h : s.noise = 0) :
    s.data.boundary s.size = (s.size:ℝ) * s.d := by
  have hp (z : Shape) (hz : z.noise = 0) : z.data.pairSum z.size = (z.d : ℝ) := by
    rw [central_of_noise hz]
    exact central_pair _ _ _ _ _
  have h₁ : s.rot.noise = 0 := by unfold Shape.noise at *; simp only [Shape.rot]; omega
  have h₂ : s.rot.rot.noise = 0 := by unfold Shape.noise at *; simp only [Shape.rot]; omega
  have ha := hp _ h₁
  have hb := hp _ h₂
  simp only [Shape.rot_data,Shape.rot_d,Shape.rot_size] at ha hb
  rw [Profile.boundary,ha,hb]
  ring

theorem central_gap {s : Shape} (h : s.noise = 0) :
    (s.size:ℝ) * s.d - s.data.countExp s.size =
      pairs s.a + pairs s.b + pairs s.c + pairs s.v := by
  have hv : s.Valid := by unfold Shape.noise at h; unfold Shape.Valid; omega
  rw [← central_boundary h,Shape.boundary_identity hv,central_of_noise h]
  simp only [Shape.mainTerm,Shape.remainderTerm,Shape.loss,central,pairs,Nat.cast_zero]
  ring

theorem central_price (l : Weights) {s : Shape} (h : s.noise = 0) :
    l.price s.data s.size = (s.size:ℝ)*s.d := by
  have h₁ : s.rot.noise = 0 := by unfold Shape.noise at *; simp only [Shape.rot]; omega
  have h₂ : s.rot.rot.noise = 0 := by unfold Shape.noise at *; simp only [Shape.rot]; omega
  have ha := central_boundary h₁
  have hb := central_boundary h₂
  simp only [Shape.rot_data,Shape.rot_d,Shape.rot_size] at ha hb
  have he := l.convex s.data s.size 0
  rw [central_boundary h,ha,hb] at he
  linarith [congrArg (· * ((s.size:ℝ)*s.d)) l.total]

def Shape.Small (s : Shape) := s.noise = 0 ∧ s.v ≤ 1 ∧ s.a ≤ 1 ∧ s.b ≤ 1 ∧ s.c ≤ 1

theorem Weights.survivor (l : Weights) {s : Shape} (h : s.Valid)
    (hd : l.threshold < s.size)
    (hbad : l.price s.data s.size ≤ s.data.best s.size) : s.Small := by
  have hn := l.centred h hd hbad
  have hh : l.price s.data s.size ≤ s.data.countExp s.size := hbad.trans (min_le_left _ _)
  rw [central_price l hn] at hh
  have hp := central_gap hn
  refine ⟨hn,?_,?_,?_,?_⟩ <;> by_contra! hg <;>
    linarith [pairs_pos hg,pairs_nonneg s.a,pairs_nonneg s.b,pairs_nonneg s.c,pairs_nonneg s.v]

end
end HG.KNRS.Tetra.Four
end KNRSMod84

-- Module 85: Projects.HG.KNRS.DualFrame
section KNRSMod85
/-! # Independent functionals and vectors evaluating them to the identity -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four

abbrev RowFrame (K V : Type) [Field K] [AddCommGroup V] [Module K V] :=
  Frame K (Dual K V) 4

theorem dual_rows [FiniteDimensional K V] (f : RowFrame K V) :
    ∃ z : Fin 4 → V, ∀ i j, f.val i (z j) = if i = j then 1 else 0 := by
  let u := Fintype.linearCombination K f.val
  have hu : Function.Injective u := f.property.fintypeLinearCombination_injective
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective
    (K := K) (V := Fin 4 → K) (V' := Dual K V) u (LinearMap.ker_eq_bot.mpr hu)
  let d (i : Fin 4) : Dual K (Dual K V) := (LinearMap.proj i).comp g
  let z (i : Fin 4) := (Module.evalEquiv K V).symm (d i)
  refine ⟨z,fun i j => ?_⟩
  have he : f.val i (z j) = d j (f.val i) :=
    DFunLike.congr_fun ((Module.evalEquiv K V).apply_symm_apply (d j)) (f.val i)
  let w (i k : Fin 4) : K := if i = k then 1 else 0
  have hw : u (w i) = f.val i := by
    change (∑ k, w i k • f.val k) = _
    simp [w,ite_smul]
  rw [he]
  change g (f.val i) j = _
  rw [← hw,show g (u (w i)) = w i from DFunLike.congr_fun hg (w i)]

def rankOne (f : Dual K V) (r : K) : Sym K V :=
  asSym (r • f.smulRight f) ⟨fun x y => by
    change r * (f x * f y) = r * (f y * f x)
    rw [mul_comm (f x)]⟩

theorem rankOne_apply (f : Dual K V) (r : K) (x y : V) :
    (rankOne f r).val x y = r * (f x * f y) := rfl

theorem rankOne_row (f : Dual K V) (r : K) (x : V) :
    (rankOne f r).val x = (r * f x) • f := by
  apply LinearMap.ext
  intro y
  rw [rankOne_apply,← mul_assoc]
  rfl

theorem rankOne_vanish (f : Dual K V) : rankOne f 0 = 0 := by
  apply sym_ext
  intro x y
  rw [rankOne_apply,zero_mul]
  rfl

theorem rankOne_support (f : Dual K V) (r : K) :
    LinearMap.range (rankOne f r).val ≤ Submodule.span K {f} := by
  rintro _ ⟨x,rfl⟩
  rw [rankOne_row]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

end Four
end
end HG.KNRS.Tetra
end KNRSMod85

-- Module 86: Projects.HG.KNRS.Increments
section KNRSMod86
/-! # Independent rank-one contributions with optional zero radii -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four

abbrev Draw (K V : Type) [Field K] [AddCommGroup V] [Module K V] :=
  RowFrame K V × (Fin 4 → Kˣ)
abbrev Radii := Fin 4 → Bool
def bit (b : Bool) : ℕ := if b then 1 else 0
def mass (r : Radii) := ∑ i, bit (r i)

def chip (w : Draw K V) (r : Radii) (i : Fin 4) : Sym K V :=
  rankOne (w.1.val i) (if r i then (w.2 i : K) else 0)

abbrev line (w : Draw K V) (i : Fin 4) := Submodule.span K {w.1.val i}
abbrev rows (B : Sym K V) := LinearMap.range B.val

variable (w : Draw K V) (r : Radii)

theorem chip_in (i : Fin 4) : rows (chip w r i) ≤ line w i :=
  rankOne_support _ _

theorem row_mem (i : Fin 4) (f : Dual K V) (h : f ∈ line w i) :
    ∃ a : K, a • w.1.val i = f := Submodule.mem_span_singleton.mp h

variable [FiniteDimensional K V]

theorem chip_rank (i : Fin 4) : rk (chip w r i) = bit (r i) := by
  obtain ⟨z,hz⟩ := dual_rows w.1
  by_cases hi : r i = true
  · have hr : rows (chip w r i) = line w i := by
      refine le_antisymm (chip_in _ _ _) (Submodule.span_le.mpr ?_)
      rintro f (rfl : f = w.1.val i)
      refine ⟨(↑(w.2 i) : K)⁻¹ • z i,?_⟩
      rw [chip,rankOne_row,map_smul,hz,if_pos hi,if_pos rfl,smul_eq_mul,mul_one,
        mul_inv_cancel₀ (w.2 i).ne_zero,one_smul]
    rw [bit,if_pos hi]
    have he := congrArg (fun W : Submodule K (Dual K V) => finrank K W) hr
    exact he.trans (finrank_span_singleton (w.1.property.ne_zero i))
  · rw [chip,if_neg hi,rankOne_vanish,bit,if_neg hi]
    exact (rk_zero_iff _).mpr rfl

theorem chip_left {i j : Fin 4} (hij : i ≠ j) :
    rows (chip w r i) ≤ rows (chip w r i - chip w r j) := by
  obtain ⟨z,hz⟩ := dual_rows w.1
  rintro _ ⟨x,rfl⟩
  refine ⟨w.1.val i x • z i,?_⟩
  change (chip w r i).val _ - (chip w r j).val _ = (chip w r i).val x
  simp [chip,rankOne_row,hz,hij.symm,smul_smul,mul_comm (w.1.val i x)]

theorem rows_diff {i j : Fin 4} (hij : i ≠ j) :
    rows (chip w r i - chip w r j) = rows (chip w r i) ⊔ rows (chip w r j) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (show (chip w r i).val x ∈
      rows (chip w r i) from ⟨x,rfl⟩)) (Submodule.mem_sup_right (show (chip w r j).val x ∈
        rows (chip w r j) from ⟨x,rfl⟩))
  refine sup_le (chip_left w r hij) ?_
  rw [← neg_sub]
  change _ ≤ LinearMap.range (-(chip w r j-chip w r i).val)
  rw [LinearMap.range_neg]
  exact chip_left w r hij.symm

theorem line_disjoint {i j : Fin 4} (hij : i ≠ j) : Disjoint (line w i) (line w j) := by
  obtain ⟨z,hz⟩ := dual_rows w.1
  rw [Submodule.disjoint_def]
  intro f hi hj
  obtain ⟨a,rfl⟩ := row_mem w _ _ hi
  obtain ⟨b,he⟩ := row_mem w _ _ hj
  have hh := DFunLike.congr_fun he (z i)
  simp [hz,hij.symm] at hh
  rw [← hh,zero_smul]

theorem rank_diff {i j : Fin 4} (hij : i ≠ j) :
    rk (chip w r i - chip w r j) = bit (r i) + bit (r j) := by
  have hd := (line_disjoint w hij).mono (chip_in w r i) (chip_in w r j)
  have he := Submodule.finrank_sup_add_finrank_inf_eq (rows (chip w r i)) (rows (chip w r j))
  rw [hd.eq_bot,finrank_bot,add_zero,← rows_diff w r hij] at he
  rw [← chip_rank w r i,← chip_rank w r j]
  exact he

end Four
end
end HG.KNRS.Tetra
end KNRSMod86

-- Module 87: Projects.HG.KNRS.Divergence
section KNRSMod87
/-! # The divergence equations on all 22 vertices -/

namespace HG.KNRS.Tetra
open Finset

def exits (v : Node) := univ.filter (fun s => src s = v)
def enters (v : Node) := univ.filter (fun s => dst s = v)
def firstStep (e : Link) : Step := ⟨e,(0 : Fin (internal e+1))⟩
def lastStep (e : Link) : Step := ⟨e,Fin.last (internal e)⟩

theorem inner_incidence : ∀ (e : Link) (j : Fin (internal e)),
    exits (inner e j) = {⟨e,j.succ⟩} ∧ enters (inner e j) = {⟨e,j.castSucc⟩} := by
  decide +kernel

theorem corner_exits : ∀ v : Corner,
    exits (.inl v) = ![{firstStep 0,firstStep 2,firstStep 4},
      {firstStep 3,firstStep 5}, {firstStep 1}, ∅] v := by decide +kernel

theorem corner_enters : ∀ v : Corner,
    enters (.inl v) = ![∅,{lastStep 0},{lastStep 2,lastStep 5},
      {lastStep 1,lastStep 3,lastStep 4}] v := by decide +kernel

variable {M : Type} [AddCommGroup M]

def divergence (a : Step → M) (x : Node) :=
  (∑ s ∈ exits x, a s) - ∑ s ∈ enters x, a s

def Conserved (a : Step → M) := ∀ x, divergence a x = 0

theorem inner_div (a : Step → M) (e : Link) (j : Fin (internal e)) :
    divergence a (inner e j) = a ⟨e,j.succ⟩ - a ⟨e,j.castSucc⟩ := by
  rw [divergence,(inner_incidence e j).1,(inner_incidence e j).2,sum_singleton,sum_singleton]

def onPath (b : Link → M) (s : Step) := b s.1

theorem Conserved.paths {a : Step → M} (h : Conserved a) :
    a = onPath (fun e => a (firstStep e)) := by
  funext s
  obtain ⟨e,j⟩ := s
  change a ⟨e,j⟩ = a (firstStep e)
  change Fin (internal e + 1) at j
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih =>
    have he := h (inner e j)
    rw [inner_div,sub_eq_zero] at he
    exact he.trans ih

theorem corner_div (b : Link → M) (v : Corner) :
    divergence (onPath b) (.inl v) =
      ![b 0 + (b 2 + b 4), b 3 + b 5 - b 0, b 1 - (b 2 + b 5), -(b 1 + (b 3 + b 4))] v := by
  have h (i j : Link) : firstStep i = firstStep j ↔ i = j :=
    ⟨fun he => congrArg Sigma.fst he, fun h => congrArg firstStep h⟩
  have k (i j : Link) : lastStep i = lastStep j ↔ i = j :=
    ⟨fun he => congrArg Sigma.fst he, fun h => congrArg lastStep h⟩
  have f (i : Link) : onPath b (firstStep i) = b i := rfl
  have g (i : Link) : onPath b (lastStep i) = b i := rfl
  rw [divergence,corner_exits,corner_enters]
  fin_cases v <;> norm_num [h,k,f,g,Fin.ext_iff]

end HG.KNRS.Tetra
end KNRSMod87

-- Module 88: Projects.HG.KNRS.DualFlow
section KNRSMod88
/-! # Pinned dual potentials are exactly the conserved frequencies -/

namespace HG.KNRS.Tetra
open Finset
open scoped Classical
variable {M : Type} [AddCommGroup M]

abbrev Potentials (M : Type) := M × M × M

def potential (p : Potentials M) : Corner → M := ![0,p.1,p.2.1,p.2.2]

def oriented (p : Potentials M) : Link → M :=
  ![p.2.1 - p.2.2,-p.1,p.2.2 - p.1,p.2.1,p.1 - p.2.1,-p.2.2]

def flow (p : Potentials M) : Step → M := onPath (oriented p)

theorem oriented_eq (p : Potentials M) (e : Link) :
    oriented p e = potential p (sideA e) - potential p (sideB e) ∨
    oriented p e = -(potential p (sideA e) - potential p (sideB e)) := by
  fin_cases e <;> simp [oriented,potential,sideA,sideB,dual,tail,head,neg_sub]

theorem flow_conserved (p : Potentials M) : Conserved (flow p) := by
  rintro (v|⟨e,j⟩)
  · rw [flow,corner_div]
    fin_cases v <;> simp [oriented]
    abel
  · change divergence (onPath (oriented p)) (inner e j) = 0
    rw [inner_div]
    exact sub_self _

def recoverFlow (a : Step → M) : Potentials M :=
  (-(a (firstStep 1)),a (firstStep 3),-(a (firstStep 5)))

theorem recover_flow (p : Potentials M) : recoverFlow (flow p) = p := by
  simp [recoverFlow,flow,onPath,oriented,firstStep]

theorem flow_recover {a : Step → M} (ha : Conserved a) : flow (recoverFlow a) = a := by
  let b (e : Link) := a (firstStep e)
  have h (v : Corner) := ha (.inl v)
  have hc (v : Corner) : divergence (onPath b) (.inl v) = 0 := by
    rw [← ha.paths]
    exact h v
  have h₀ : b 0 + (b 2 + b 4) = 0 := (corner_div b 0).symm.trans (hc 0)
  have h₁ : b 3 + b 5 - b 0 = 0 := (corner_div b 1).symm.trans (hc 1)
  have h₂ : b 1 - (b 2 + b 5) = 0 := (corner_div b 2).symm.trans (hc 2)
  have he₀ : b 3 - -b 5 = b 0 := by rw [sub_neg_eq_add]; exact sub_eq_zero.mp h₁
  have he₂ : -b 5 - -b 1 = b 2 := by rw [sub_eq_zero.mp h₂]; abel
  have he₄ : -b 1 - b 3 = b 4 := by
    apply sub_eq_zero.mp
    calc
      _ = -(b 0 + (b 2 + b 4)) - (b 3 + b 5 - b 0) - (b 1 - (b 2 + b 5)) := by abel
      _ = 0 := by rw [h₀,h₁,h₂]; simp
  have he : oriented (recoverFlow a) = b := by
    funext e
    fin_cases e
    · exact he₀
    · exact neg_neg _
    · exact he₂
    · rfl
    · exact he₄
    · exact neg_neg _
  exact (congrArg onPath he).trans ha.paths.symm

def flowEquiv : Potentials M ≃ {a : Step → M // Conserved a} where
  toFun p := ⟨flow p,flow_conserved p⟩
  invFun a := recoverFlow a.val
  left_inv := recover_flow
  right_inv a := Subtype.ext (flow_recover a.property)

theorem flow_sum [Fintype M] {R : Type} [AddCommMonoid R] (f : (Step → M) → R) :
    (∑ a, if Conserved a then f a else 0) = ∑ p : Potentials M, f (flow p) := by
  rw [← sum_filter, sum_subtype (p := Conserved) _ (by simp)]
  exact ((flowEquiv (M := M)).sum_comp (fun a => f a.val)).symm

end HG.KNRS.Tetra
end KNRSMod88

-- Module 89: Projects.HG.KNRS.PinnedIncrements
section KNRSMod89
/-! # The independent increments are uniquely determined by the pinned tuple -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four

def pin (A : Corner → Sym K V) : Potentials (Sym K V) :=
  (A 1-A 0,A 2-A 0,A 3-A 0)

theorem potential_pin (A : Corner → Sym K V) (i : Corner) :
    potential (pin A) i = A i-A 0 := by
  fin_cases i <;> simp [potential,pin]

theorem pin_diff {A B : Corner → Sym K V} (he : pin A = pin B) (i j : Corner) :
    A i-A j = B i-B j := by
  have h : ∀ i, A i-A 0 = B i-B 0 := fun i => by rw [← potential_pin,he,potential_pin]
  rw [← sub_sub_sub_cancel_right (A i) (A j) (A 0),h,h,sub_sub_sub_cancel_right]

variable [FiniteDimensional K V] {w w' : Draw K V} {r : Radii}

omit [FiniteDimensional K V] in
theorem avoid (i j k : Corner) (hi : i ≠ k) (hj : j ≠ k)
    {z : V} (hz : ∀ l, w.1.val l z = if l = k then 1 else 0)
    {f : Dual K V} (h : f ∈ line w i ⊔ line w j) : f z = 0 := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨m,rfl⟩ := row_mem w _ _ ha
  obtain ⟨n,rfl⟩ := row_mem w _ _ hb
  simp [hz,hi,hj]

theorem triangle_zero {f : Dual K V}
    (h01 : f ∈ line w 0 ⊔ line w 1) (h02 : f ∈ line w 0 ⊔ line w 2)
    (h12 : f ∈ line w 1 ⊔ line w 2) : f = 0 := by
  obtain ⟨z,hz⟩ := dual_rows w.1
  have h0 := avoid 1 2 0 (by decide) (by decide) (fun i => hz i 0) h12
  have h1 := avoid 0 2 1 (by decide) (by decide) (fun i => hz i 1) h02
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp h01
  obtain ⟨m,rfl⟩ := row_mem w _ _ ha
  obtain ⟨n,rfl⟩ := row_mem w _ _ hb
  simp [hz] at h0 h1
  rw [h0,h1,zero_smul,zero_smul,zero_add]

theorem pin_chip_injective (he : pin (chip w r) = pin (chip w' r)) :
    chip w r = chip w' r := by
  let D := chip w r 0 - chip w' r 0
  have hd (i : Corner) : D = chip w r i - chip w' r i := by
    unfold D
    have hi := pin_diff he i 0
    calc
      _ = chip w r i - chip w' r i - ((chip w r i - chip w r 0) -
          (chip w' r i - chip w' r 0)) := by abel
      _ = _ := by rw [hi,sub_self,sub_zero]
  have hf (x : V) (i j : Corner) (hij : i ≠ j) : D.val x ∈ line w i ⊔ line w j := by
    have h : rows (chip w r i - chip w r j) ≤ line w i ⊔ line w j := by
      rw [rows_diff w r hij]
      exact sup_le_sup (chip_in w r i) (chip_in w r j)
    have hh : rows (chip w' r i) ≤ line w i ⊔ line w j := by
      rw [pin_diff he i j] at h
      exact (chip_left w' r hij).trans h
    rw [hd i]
    exact Submodule.sub_mem _
      ((chip_in w r i).trans le_sup_left (show (chip w r i).val x ∈ rows (chip w r i) from ⟨x,rfl⟩))
      (hh (show (chip w' r i).val x ∈ rows (chip w' r i) from ⟨x,rfl⟩))
  have h0 : D = 0 := by
    apply Subtype.ext
    exact LinearMap.ext fun x => triangle_zero (hf x 0 1 (by decide))
      (hf x 0 2 (by decide)) (hf x 1 2 (by decide))
  funext i
  exact sub_eq_zero.mp ((hd i).symm.trans h0)

end Four
end
end HG.KNRS.Tetra
end KNRSMod89

-- Module 90: Projects.HG.KNRS.RankDistances
section KNRSMod90
/-! # The six distances in dual-edge order -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four

abbrev Distances := Link → ℕ

def dist (A : Potentials (Sym K V)) : Distances := fun e => rk (oriented A e)
def radial (r : Radii) : Distances := fun e => bit (r (sideA e)) + bit (r (sideB e))
def Profile.distances (p : Profile) (D : ℕ) : Distances :=
  ![D-(p.t₁+p.bc),D-p.a,D-(p.t₂+p.ca),D-p.b,D-(p.t₃+p.ab),D-p.c]

def info (A : Potentials (Sym K V)) : Profile := pattern A.1 A.2.1 A.2.2

theorem oriented_rank (A : Potentials (Sym K V)) (e : Link) :
    dist A e = rk (potential A (sideA e) - potential A (sideB e)) := by
  unfold dist
  rcases oriented_eq A e with h|h
  · rw [h]
  · rw [h,rk_neg]

theorem distinct_sides : ∀ e, sideA e ≠ sideB e := by decide +kernel

theorem dist_pin [FiniteDimensional K V] (w : Draw K V) (r : Radii) :
    dist (pin (chip w r)) = radial r := by
  funext e
  rw [oriented_rank,potential_pin,potential_pin,sub_sub_sub_cancel_right]
  exact rank_diff w r (distinct_sides e)

theorem rank_null [FiniteDimensional K V] (A : Sym K V) :
    rk A = finrank K V - nullity A := Nat.eq_sub_of_add_eq (rk_nullity A)

theorem dist_info [Fintype V] (A : Potentials (Sym K V)) :
    dist A = (info A).distances (finrank K V) := by
  have h (B C : Sym K V) :
      rk (B-C) = finrank K V - (excess B C + finrank K ↥(rad B ⊓ rad C)) := by
    rw [rank_null,excess_sum]
  funext e
  fin_cases e
  · exact h _ _
  · exact (rk_neg _).trans (rank_null _)
  · exact h _ _
  · exact rank_null _
  · exact h _ _
  · exact (rk_neg _).trans (rank_null _)

theorem radial_inj : Function.Injective radial := by
  have h : ∀ r s : Radii, radial r = radial s → r = s := by decide +kernel
  exact fun r s => h r s

theorem radial_mass (r : Radii) : radial r 0 + radial r 1 = mass r := by
  rw [mass,Fin.sum_univ_four]
  change bit (r 2) + bit (r 3) + (bit (r 0) + bit (r 1)) =
    bit (r 0) + bit (r 1) + bit (r 2) + bit (r 3)
  omega

end Four
end
end HG.KNRS.Tetra
end KNRSMod90

-- Module 91: Projects.HG.KNRS.FinitePatterns
section KNRSMod91
/-! # Uniform finite lists of patterns and distances for a fixed dimension -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four

def decode (D : ℕ) (v : Fin 11 → Fin (D+1)) : Profile :=
  ⟨v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10⟩

def profiles (D : ℕ) : Finset Profile := univ.image (decode D)
def distances (D : ℕ) : Finset Distances :=
  univ.image (fun v : Link → Fin (D+1) => fun e => (v e).val)

theorem info_mem [Fintype V] (A : Potentials (Sym K V)) :
    info A ∈ profiles (finrank K V) := by
  let D := finrank K V
  let cod (S : Submodule K V) : Fin (D+1) := ⟨finrank K S,Nat.lt_succ_of_le S.finrank_le⟩
  let gap (B C : Sym K V) : Fin (D+1) := ⟨excess B C,Nat.lt_succ_of_le (excess_dim B C)⟩
  let R := rad A.1
  let S := rad A.2.1
  let T := rad A.2.2
  let v : Fin 11 → Fin (D+1) := ![cod (core R S T),cod (hull R S T),cod R,cod S,cod T,
    cod (S ⊓ T),cod (T ⊓ R),cod (R ⊓ S),gap A.2.1 A.2.2,gap A.2.2 A.1,gap A.1 A.2.1]
  exact mem_image.mpr ⟨v,mem_univ _,rfl⟩

theorem dist_mem [FiniteDimensional K V] (A : Potentials (Sym K V)) :
    dist A ∈ distances (finrank K V) := by
  have hr (e : Link) : dist A e ≤ finrank K V := by
    unfold dist
    rw [rank_null]
    exact Nat.sub_le _ _
  exact mem_image.mpr ⟨fun e => ⟨dist A e,Nat.lt_succ_of_le (hr e)⟩,mem_univ _,rfl⟩

theorem radial_mem {D : ℕ} (hd : 2 ≤ D) (r : Radii) : radial r ∈ distances D := by
  have hb (b : Bool) : bit b ≤ 1 := by cases b <;> decide
  have h (e : Link) : radial r e ≤ D := (Nat.add_le_add (hb _) (hb _)).trans hd
  exact mem_image.mpr ⟨fun e => ⟨radial r e,Nat.lt_succ_of_le (h e)⟩,mem_univ _,rfl⟩

end Four
end
end HG.KNRS.Tetra
end KNRSMod91

-- Module 92: Projects.HG.KNRS.DistancePrice
section KNRSMod92
/-! # Price and uniqueness of the surviving rank patterns -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four

def Weights.exponent (l : Weights) (D : ℕ) (k : Distances) : ℝ :=
  (D:ℝ) * (l.a * ((k 0:ℝ)+k 1) + l.b * ((k 2:ℝ)+k 3) + l.c * ((k 4:ℝ)+k 5))

theorem profile_exponent [Fintype V] (l : Weights) (A : Potentials (Sym K V)) :
    l.exponent (finrank K V) (dist A) = l.price (info A) (finrank K V) := by
  rw [dist_info]
  have h (B C : Sym K V) : excess B C + finrank K ↥(rad B ⊓ rad C) ≤ finrank K V := by
    rw [excess_sum]
    exact (LinearMap.ker _).finrank_le
  have h' (B : Sym K V) : nullity B ≤ finrank K V := (LinearMap.ker _).finrank_le
  have he (B C E : Sym K V) :
      ((finrank K V - (excess C E + finrank K ↥(rad C ⊓ rad E)) : ℕ) : ℝ) +
        ((finrank K V - nullity B : ℕ) : ℝ) = (pattern B C E).pairSum (finrank K V) := by
    rw [Nat.cast_sub (h C E),Nat.cast_sub (h' B),Nat.cast_add,Profile.pairSum]
    simp only [pattern]
    ring
  rw [Weights.exponent,Weights.price]
  apply congrArg (fun x => (finrank K V:ℝ)*x)
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·)
    · exact congrArg (fun x => l.a * x) (he A.1 A.2.1 A.2.2)
    · exact congrArg (fun x => l.b * x) (he A.2.1 A.2.2 A.1)
  · exact congrArg (fun x => l.c * x) (he A.2.2 A.1 A.2.1)

theorem radial_exponent (l : Weights) (D : ℕ) (r : Radii) :
    l.exponent D (radial r) = ((D*mass r:ℕ) : ℝ) := by
  have h₁ : radial r 2 + radial r 3 = mass r := by
    rw [mass,Fin.sum_univ_four]
    change bit (r 1) + bit (r 3) + (bit (r 0) + bit (r 2)) =
      bit (r 0) + bit (r 1) + bit (r 2) + bit (r 3)
    omega
  have h₂ : radial r 4 + radial r 5 = mass r := by
    rw [mass,Fin.sum_univ_four]
    change bit (r 1) + bit (r 2) + (bit (r 0) + bit (r 3)) =
      bit (r 0) + bit (r 1) + bit (r 2) + bit (r 3)
    omega
  rw [Weights.exponent,← Nat.cast_add,← Nat.cast_add,← Nat.cast_add,radial_mass,h₁,h₂,
    ← add_mul,← add_mul,l.total,one_mul,Nat.cast_mul]

def candidate (D : ℕ) (r : Radii) : Profile :=
  (central (D-mass r) (bit (r 0)) (bit (r 1)) (bit (r 2)) (bit (r 3))).data

theorem bit_eq {n : ℕ} (h : n ≤ 1) : bit (decide (n = 1)) = n := by
  interval_cases n <;> rfl

theorem central_distances (u : ℕ) (r : Radii) :
    let s := central u (bit (r 0)) (bit (r 1)) (bit (r 2)) (bit (r 3))
    s.data.distances s.size = radial r := by
  dsimp only
  funext e
  let s := central u (bit (r 0)) (bit (r 1)) (bit (r 2)) (bit (r 3))
  fin_cases e
  · change s.size - (s.data.t₁ + s.data.bc) = bit (r 2) + bit (r 3)
    simp only [s,Shape.data,Shape.size,Shape.d,central]; omega
  · change s.size - s.data.a = bit (r 0) + bit (r 1)
    simp only [s,Shape.data,Shape.size,Shape.d,central]; omega
  · change s.size - (s.data.t₂ + s.data.ca) = bit (r 1) + bit (r 3)
    simp only [s,Shape.data,Shape.size,Shape.d,central]; omega
  · change s.size - s.data.b = bit (r 0) + bit (r 2)
    simp only [s,Shape.data,Shape.size,Shape.d,central]; omega
  · change s.size - (s.data.t₃ + s.data.ab) = bit (r 1) + bit (r 2)
    simp only [s,Shape.data,Shape.size,Shape.d,central]; omega
  · change s.size - s.data.c = bit (r 0) + bit (r 3)
    simp only [s,Shape.data,Shape.size,Shape.d,central]; omega

theorem small_candidate {s : Shape} (h : s.Small) :
    ∃ r : Radii, s.data.distances s.size = radial r ∧ s.data = candidate s.size r := by
  let r : Radii := ![decide (s.v=1),decide (s.a=1),decide (s.b=1),decide (s.c=1)]
  have h0 : bit (r 0) = s.v := bit_eq h.2.1
  have h1 : bit (r 1) = s.a := bit_eq h.2.2.1
  have h2 : bit (r 2) = s.b := bit_eq h.2.2.2.1
  have h3 : bit (r 3) = s.c := bit_eq h.2.2.2.2
  have hc : central s.u (bit (r 0)) (bit (r 1)) (bit (r 2)) (bit (r 3)) = s := by
    rw [h0,h1,h2,h3,← central_of_noise h.1]
  have hd : s.size - mass r = s.u := by
    rw [mass,Fin.sum_univ_four,h0,h1,h2,h3,Shape.size,Shape.d]
    have hn := h.1
    unfold Shape.noise at hn
    omega
  have he := central_distances s.u r
  dsimp only at he
  rw [hc] at he
  exact ⟨r,he,by rw [candidate,hd,hc]⟩

end Four
end
end HG.KNRS.Tetra
end KNRSMod92

-- Module 93: Projects.HG.KNRS.ScaleRecord
section KNRSMod93
/-! # Recording the scale of each independent functional -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four

abbrev Inactive (r : Radii) := {i : Fin 4 // ¬r i = true}

theorem inactive_count (r : Radii) : Nat.card (Inactive r) = 4 - mass r := by
  unfold Inactive mass bit
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,Fintype.card_fin,
    Fintype.card_subtype,sum_boole,Nat.cast_id]

def encode (r : Radii) (z : Fin 4 → V) (w : Draw K V) :
    (Fin 4 → K) × (Inactive r → Dual K V) :=
  (fun i => if r i then w.1.val i (z i) else (w.2 i : K),fun i => w.1.val i.val)

theorem recover_row {f g : Dual K V} {a b : Kˣ} {z : V}
    (h : rankOne f (a : K) = rankOne g (b : K))
    (hz : f z = g z) (hn : f z ≠ 0) : f = g ∧ a = b := by
  have he (x : V) := congrArg (fun B : Sym K V => B.val z x) h
  simp only [rankOne_apply] at he
  have hd := he z
  rw [← hz] at hd
  have hc := mul_right_cancel₀ (mul_ne_zero hn hn) hd
  refine ⟨?_,Units.ext hc⟩
  apply LinearMap.ext
  intro x
  have hx := he x
  rw [← hz,← hc] at hx
  exact mul_left_cancel₀ hn (mul_left_cancel₀ a.ne_zero hx)

theorem encode_inj {r : Radii} {w w' : Draw K V} {z : Fin 4 → V}
    (hw : chip w r = chip w' r) (hn : ∀ i, r i = true → w.1.val i (z i) ≠ 0)
    (he : encode r z w = encode r z w') : w = w' := by
  have h (i : Fin 4) : w.1.val i = w'.1.val i ∧ w.2 i = w'.2 i := by
    have hi := congrFun (congrArg Prod.fst he) i
    by_cases hr : r i = true
    · have hc := congrFun hw i
      simp only [chip,hr,if_true] at hc
      simp only [encode,hr,if_true] at hi
      exact recover_row hc hi (hn i hr)
    · simp only [encode,hr] at hi
      exact ⟨congrFun (congrArg Prod.snd he) ⟨i,hr⟩,Units.ext hi⟩
  exact Prod.ext (Subtype.ext (funext fun i => (h i).1)) (funext fun i => (h i).2)

theorem chip_scale {r : Radii} {w w' : Draw K V} {i : Fin 4} {x : V}
    (hw : chip w r = chip w' r) (hi : r i = true) (hx : w'.1.val i x = 1) :
    w.1.val i x ≠ 0 := by
  have he := congrArg (fun A : Sym K V => A.val x x) (congrFun hw i)
  intro hz
  simp [chip,hi,rankOne_apply,hx,hz] at he
  exact (w'.2 i).ne_zero he.symm

end Four
end
end HG.KNRS.Tetra
end KNRSMod93

-- Module 94: Projects.HG.KNRS.RadialLower
section KNRSMod94
/-! # Matching lower bound for each of the sixteen radial patterns -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four
variable [Fintype K] [Fintype V]
local instance : Fintype (Dual K V) := AtRad.dualEnum

theorem draw_card (h : 4 ≤ (finrank K V)) :
    ((Fintype.card K):ℝ)^((finrank K V)*4) * margin (Fintype.card K) ^ 8 * ((Fintype.card K):ℝ)^4 ≤ Nat.card (Draw K V) := by
  have hd : 4 ≤ finrank K (Dual K V) := by rw [Subspace.dual_finrank_eq]; exact h
  have hl := frame_count_lower hd
  rw [Subspace.dual_finrank_eq] at hl
  rw [Draw,Nat.card_prod,Nat.card_fun,Nat.card_units,Nat.card_eq_fintype_card (α := K),
    Nat.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub Fintype.card_pos,Nat.cast_one]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hl (by positivity))
  have he : ((Fintype.card K):ℝ)-1 = margin (Fintype.card K) * (Fintype.card K) := by
    rw [margin,sub_mul,one_mul,inv_mul_cancel₀ (by positivity)]
  rw [he,mul_pow]
  ring

theorem scale_card (r : Radii) :
    Nat.card ((Fin 4 → K) × (Inactive r → Dual K V)) =
      (Fintype.card K)^4 * (Fintype.card K)^((finrank K V)*(4-mass r)) := by
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fun,Nat.card_fin,inactive_count,
    Module.natCard_eq_pow_finrank (V := Dual K V) (K := K),
    Subspace.dual_finrank_eq,Nat.card_eq_fintype_card (α := K),← pow_mul]

theorem scale_fibre {r : Radii} {X : Type} {w : X → Draw K V} (hi : Function.Injective w)
    (hp : ∀ x y, pin (chip (w x) r) = pin (chip (w y) r)) :
    (Nat.card X : ℝ) ≤ ((Fintype.card K):ℝ)^4 * ((Fintype.card K):ℝ)^((finrank K V)*(4-mass r)) := by
  cases isEmpty_or_nonempty X with
  | inl _ => simp; positivity
  | inr h =>
    obtain ⟨o⟩ := h
    obtain ⟨z,hz⟩ := dual_rows (w o).1
    let f (x : X) := encode r z (w x)
    have hf : Function.Injective f := by
      intro x y he
      apply hi
      refine encode_inj (pin_chip_injective (hp x y)) ?_ he
      intro i hri
      exact chip_scale (pin_chip_injective (hp x o)) hri (by simp [hz])
    have hu := Nat.card_le_card_of_injective f hf
    rw [scale_card] at hu
    exact_mod_cast hu

abbrev Matches (K V : Type) [Field K] [AddCommGroup V] [Module K V] (k : Distances) :=
  {A : Potentials (Sym K V) // dist A = k}

theorem radial_count_lower (h : 4 ≤ (finrank K V)) (r : Radii) :
    ((Fintype.card K):ℝ)^((finrank K V)*mass r) * margin (Fintype.card K) ^ 8 ≤ Nat.card (Matches K V (radial r)) := by
  let f (w : Draw K V) : Matches K V (radial r) := ⟨pin (chip w r),dist_pin w r⟩
  have he (b : Matches K V (radial r)) (x y : {x // f x = b}) :
      pin (chip x.val r) = pin (chip y.val r) := by
    have hu := congrArg Subtype.val (x.property.trans y.property.symm)
    exact hu
  have hf := fibre_card_le f (fun b => scale_fibre Subtype.val_injective (he b))
  have hm : mass r ≤ 4 := by
    rw [← radial_mass]
    have hb (b : Bool) : bit b ≤ 1 := by cases b <;> decide
    unfold radial
    exact Nat.add_le_add (Nat.add_le_add (hb _) (hb _)) (Nat.add_le_add (hb _) (hb _))
  have hs := (draw_card h).trans hf
  rw [show (finrank K V)*4 = (finrank K V)*mass r + (finrank K V)*(4-mass r) by rw [← Nat.mul_add,Nat.add_sub_of_le hm],
    pow_add] at hs
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((Fintype.card K):ℝ)^4 * ((Fintype.card K):ℝ)^((finrank K V)*(4-mass r)))
  exact le_trans (le_of_eq (by ring)) hs

end Four
end
end HG.KNRS.Tetra
end KNRSMod94

-- Module 95: Projects.HG.KNRS.PatternEnvelope
section KNRSMod95
/-! # A finite envelope for each weighted distance class -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four

def eligible (l : Weights) (D : ℕ) (k : Distances) (p : Profile) : Prop :=
  Feasible p D ∧ p.distances D = k ∧ l.price p D = l.exponent D k

def entry (l : Weights) (D : ℕ) (k : Distances) (p : Profile) (q : ℕ) : ℝ :=
  if eligible l D k p then budget q (10*D) (p.best D - l.exponent D k) else 0

def cover (l : Weights) (D : ℕ) (k : Distances) (q : ℕ) : ℝ :=
  ∑ p : ↥(profiles D), entry l D k p q

variable [Fintype K] [Fintype V]

def weighted (K V : Type) [Field K] [AddCommGroup V] [Module K V] [Fintype K] [Fintype V]
    (l : Weights) (k : Distances) : ℝ :=
  (Nat.card (Matches K V k) : ℝ) / (Fintype.card K : ℝ)^(l.exponent (finrank K V) k)

def record {k : Distances} (x : Matches K V k) : ↥(profiles (finrank K V)) :=
  ⟨info x.val, info_mem x.val⟩

theorem class_upper (k : Distances) (p : ↥(profiles (finrank K V))) :
    AtMost (Fintype.card K) {x : Matches K V k // record x = p} (10*(finrank K V)) (p.val.best (finrank K V)) := by
  let X := {x : Matches K V k // record x = p}
  let L : Batch K V p.val X := {
    a x := x.val.val.1
    b x := x.val.val.2.1
    c x := x.val.val.2.2
    inj := fun x y h₁ h₂ h₃ => Subtype.ext (Subtype.ext (Prod.ext h₁ (Prod.ext h₂ h₃)))
    pat := fun x => congrArg Subtype.val x.property }
  exact L.best_upper

theorem entry_upper (l : Weights) (k : Distances) (p : ↥(profiles (finrank K V))) :
    (Nat.card {x : Matches K V k // record x = p} : ℝ) / ((Fintype.card K):ℝ)^(l.exponent (finrank K V) k) ≤
      entry l (finrank K V) k p (Fintype.card K) := by
  rw [entry]
  split
  · have hu := class_upper (K := K) k p
    have hq : 0 < ((Fintype.card K):ℝ) := by positivity
    refine (div_le_div_of_nonneg_right hu (Real.rpow_nonneg hq.le _)).trans ?_
    rw [budget,budget,Real.rpow_sub hq,div_right_comm]
  · rename_i h
    haveI : IsEmpty {x : Matches K V k // record x = p} := by
      constructor
      intro x
      apply h
      have hr : info x.val.val = p.val := congrArg Subtype.val x.property
      rw [eligible,← hr]
      exact ⟨pattern_feasible _ _ _, (dist_info x.val.val).symm.trans x.val.property,
        (profile_exponent l x.val.val).symm.trans (congrArg (l.exponent (finrank K V)) x.val.property)⟩
    simp

theorem weighted_upper (l : Weights) (k : Distances) :
    weighted K V l k ≤ cover l (finrank K V) k (Fintype.card K) := by
  rw [weighted,cover,← Nat.card_congr (Equiv.sigmaFiberEquiv (record (K := K) (V := V)
    (k := k))),Nat.card_sigma,Nat.cast_sum,sum_div]
  exact sum_le_sum fun p _ => entry_upper l k p

theorem weighted_lower (l : Weights) (h : 4 ≤ (finrank K V)) (r : Radii) :
    margin (Fintype.card K) ^ 8 ≤ weighted K V l (radial r) := by
  rw [weighted,radial_exponent,Real.rpow_natCast,le_div_iff₀ (by positivity),mul_comm]
  exact radial_count_lower h r

end Four
end
end HG.KNRS.Tetra
end KNRSMod95

-- Module 96: Projects.HG.KNRS.LeadingPatterns
section KNRSMod96
/-! # At most one leading pattern at each six-tuple of distances -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section

namespace Four
variable {l : Weights} {D : ℕ} {p : Profile} {k : Distances}

theorem eligible.leading (h : eligible l D k p) (hd : l.threshold < D)
    (he : l.exponent D k ≤ p.best D) :
    p.best D = l.exponent D k ∧ ∃ r : Radii, k = radial r ∧ p = candidate D r := by
  let s := p.shape D
  have hs : s.size = D := h.1.size_eq
  have hp : s.data = p := h.1.data_eq
  have hv : s.Valid := h.1.valid
  have hb : s.Small := l.survivor hv (by rwa [hs]) (by rw [hs,hp,h.2.2]; exact he)
  obtain ⟨r,hk,hr⟩ := small_candidate hb
  rw [hp,hs,h.2.1] at hk
  rw [hp,hs] at hr
  refine ⟨le_antisymm ((min_le_left _ _).trans ?_) he,r,hk,hr⟩
  have hu : s.data.countExp s.size ≤ l.price s.data s.size := by
    rw [central_price l hb.1]
    linarith [central_gap hb.1,pairs_nonneg s.a,pairs_nonneg s.b,pairs_nonneg s.c,
      pairs_nonneg s.v]
  rwa [hp,hs,h.2.2] at hu

def leading (l : Weights) (D : ℕ) (k : Distances) (p : Profile) : ℝ :=
  if eligible l D k p ∧ l.exponent D k ≤ p.best D then 1 else 0

def expected (k : Distances) : ℝ := if ∃ r : Radii, k = radial r then 1 else 0

theorem leading_sum (hd : l.threshold < D) (k : Distances) :
    ∑ p : ↥(profiles D), leading l D k p.val ≤ expected k := by
  unfold leading expected
  split
  · rename_i h
    obtain ⟨r,rfl⟩ := h
    let P (p : ↥(profiles D)) := eligible l D (radial r) p.val ∧
      l.exponent D (radial r) ≤ p.val.best D
    have hu (p : ↥(profiles D)) (hp : P p) : p.val = candidate D r := by
      obtain ⟨_,s,hs,he⟩ := hp.1.leading hd hp.2
      rw [radial_inj hs]
      exact he
    rw [sum_boole]
    exact_mod_cast card_le_one.mpr (fun p hp q hq => Subtype.ext
      ((hu p (mem_filter.mp hp).2).trans (hu q (mem_filter.mp hq).2).symm))
  · rename_i h
    apply le_of_eq
    apply sum_eq_zero
    intro p _
    apply if_neg
    rintro ⟨hp,he⟩
    obtain ⟨_,r,hr,_⟩ := hp.leading hd he
    exact h ⟨r,hr⟩

open Filter Topology
variable {ι : Type} {f : Filter ι} {q : ι → ℕ}

theorem entry_limit (hd : l.threshold < D)
    (hq : Tendsto (fun i => (q i : ℝ)) f atTop) (k : Distances) (p : Profile) :
    Tendsto (fun i => entry l D k p (q i)) f (𝓝 (leading l D k p)) := by
  have hm : Tendsto (fun i => margin (q i)^(10*D)) f (𝓝 1) := by
    simpa only [one_pow] using (margin_limit hq).pow (10*D)
  by_cases h : eligible l D k p
  · by_cases he : l.exponent D k ≤ p.best D
    · have hb := (h.leading hd he).1
      simp only [entry,leading,h,true_and,budget,hb,sub_self,Real.rpow_zero,
        le_refl,if_true,one_div]
      simpa only [inv_one] using hm.inv₀ one_ne_zero
    · have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr (lt_of_not_ge he))).comp hq
      have hdiv : Tendsto (fun i => (q i : ℝ) ^ (-(l.exponent D k - p.best D)) / margin (q i) ^ (10 * D)) f (𝓝 (0 / 1)) :=
        ht.div hm one_ne_zero
      simpa only [entry,leading,if_pos h,if_neg (show ¬(eligible l D k p ∧
        l.exponent D k ≤ p.best D) from fun hu => he hu.2),budget,
        neg_sub,zero_div] using hdiv
  · simp only [entry,leading,h,false_and,if_false]
    exact tendsto_const_nhds

theorem cover_limit (hd : l.threshold < D)
    (hq : Tendsto (fun i => (q i : ℝ)) f atTop) (k : Distances) :
    Tendsto (fun i => max (cover l D k (q i)) (expected k)) f (𝓝 (expected k)) := by
  have hl : Tendsto (fun i => cover l D k (q i)) f
      (𝓝 (∑ p : ↥(profiles D), leading l D k p.val)) :=
    tendsto_finsetSum _ fun p _ => entry_limit hd hq k p.val
  simpa only [max_eq_right (leading_sum hd k)] using
    hl.max (tendsto_const_nhds (x := expected k))

theorem weighted_limit (F : ι → Type) [∀ i, Field (F i)] [∀ i, Fintype (F i)]
    (W : ι → Type) [∀ i, AddCommGroup (W i)] [∀ i, Module (F i) (W i)] [∀ i, Fintype (W i)]
    (hdim : ∀ i, Module.finrank (F i) (W i) = D) (hD : 4 ≤ D) (hd : l.threshold < D)
    (hq : Tendsto (fun i => (Fintype.card (F i) : ℝ)) f atTop) (k : Distances) :
    Tendsto (fun i => weighted (F i) (W i) l k) f (𝓝 (expected k)) := by
  have hlo := ((margin_limit hq).pow 8).const_mul (expected k)
  rw [one_pow,mul_one] at hlo
  refine hlo.squeeze (cover_limit hd hq k) (fun i => ?_) (fun i => ?_)
  · rw [expected]
    split
    · rename_i h
      obtain ⟨r,rfl⟩ := h
      dsimp only
      rw [one_mul]
      exact weighted_lower l (by rwa [hdim]) r
    · dsimp only
      rw [zero_mul,weighted]
      positivity
  · apply le_max_of_le_left
    rw [← hdim i]
    exact weighted_upper l k

end Four
end
end HG.KNRS.Tetra
end KNRSMod96

-- Module 97: Projects.HG.KNRS.Expansion
section KNRSMod97
/-! # Expanding the six face products and integrating the random labels -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section

abbrev PairState := Setting × Setting

def facial (w : Step → PairState) (v : Corner) :=
  ∏ s : Step, if s.1 ∈ boundary v then pairSignal (w s) else 1
def faceProduct (w : Step → PairState) := ∏ v : Corner, (1 + facial w v)

def placement (w : Step → Link → PairState) (v : Corner) (s : Mask) :=
  ∏ γ ∈ s, facial (fun a => w a γ) v

theorem pick_masks (w : Step → Link → PairState) :
    (∏ γ, faceProduct (fun a => w a γ)) =
      ∑ β : Pattern, ∏ v, placement w v (β v) := by
  unfold faceProduct
  rw [prod_comm,← Fintype.prod_sum (placement w)]
  apply prod_congr rfl
  intro v _
  rw [prod_one_add,powerset_univ]
  rfl

theorem placement_prod (w : Step → Link → PairState) (v : Corner) (s : Mask) :
    placement w v s = ∏ a : Step, if a.1 ∈ boundary v then maskValue (w a) s else 1 := by
  unfold placement facial
  rw [prod_comm]
  apply prod_congr rfl
  intro a _
  by_cases h : a.1 ∈ boundary v <;> simp [h,maskValue]

theorem boundary_prod (e : Link) (g : Corner → ℝ) :
    (∏ v, if e ∈ boundary v then g v else 1) = g (sideA e) * g (sideB e) := by
  have h (v : Corner) : (if e ∈ boundary v then g v else 1) =
      (if v = sideA e then g v else 1) * (if v = sideB e then g v else 1) := by
    have he : sideA e ≠ sideB e := port_distinct _
    simp only [sides]
    split_ifs <;> simp_all
  simp only [h,prod_mul_distrib]
  simp

theorem expansion (w : Step → Link → PairState) :
    (∏ γ, faceProduct (fun a => w a γ)) =
      ∑ β : Pattern, ∏ s : Step, maskValue (w s) (β (sideA s.1)) *
        maskValue (w s) (β (sideB s.1)) := by
  rw [pick_masks]
  apply sum_congr rfl
  intro β _
  simp_rw [placement_prod]
  rw [prod_comm]
  exact prod_congr rfl fun s _ => boundary_prod s.1 (fun v => maskValue (w s) (β v))

variable {F : Type} [Field F] [Fintype F] (P : Score) (ρ : ℝ)

def assignmentWeight (f : Node → Atom F) (u : Step → ChoicePair F) :=
  ∏ s, edgeWeight P ρ (f (src s)) (f (dst s)) (u s)

def observed (u : Step → ChoicePair F) (γ : Link) (s : Step) := word (u s) γ

theorem integrated_expansion (f : Node → Atom F) :
    (∑ u, assignmentWeight P ρ f u * ∏ γ, faceProduct (observed u γ)) =
      ∑ β : Pattern, ∏ s, weightFactor P ρ f β s := by
  have he (u : Step → ChoicePair F) := expansion (fun s => word (u s))
  unfold observed
  simp_rw [he,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro β _
  unfold weightFactor edgeMoment
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro u _
  conv_rhs => rw [prod_mul_distrib]
  rfl

end
end HG.KNRS.Tetra
end KNRSMod97

-- Module 98: Projects.HG.KNRS.FourPoint
section KNRSMod98
/-! # The four-point limit for arbitrary real edge markers, including zero -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four
variable [Fintype K] [Fintype V]

def monomial (w : Link → ℝ) (k : Distances) : ℝ := ∏ e, w e ^ k e

def rankSum (K V : Type) [Field K] [AddCommGroup V] [Module K V] [Fintype K] [Fintype V]
    (l : Weights) (w : Link → ℝ) : ℝ :=
  ∑ A : Potentials (Sym K V), monomial w (dist A) /
    (Fintype.card K : ℝ)^(l.exponent (finrank K V) (dist A))

theorem rankSum_eq (l : Weights) (w : Link → ℝ) :
    rankSum K V l w = ∑ k ∈ distances (finrank K V), monomial w k * weighted K V l k := by
  let c (k : Distances) := monomial w k / (Fintype.card K : ℝ)^(l.exponent (finrank K V) k)
  have hf (k : Distances) : monomial w k * weighted K V l k =
      ∑ A : Potentials (Sym K V), if dist A = k then c k else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,weighted,Matches,Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    unfold c
    ring
  simp_rw [hf]
  rw [sum_comm]
  exact sum_congr rfl fun A _ => by simp only [sum_ite_eq,if_pos (dist_mem A),c]

theorem radial_expansion (w : Link → ℝ) :
    ∑ r : Radii, monomial w (radial r) = ∏ v : Corner, (1 + ∏ e ∈ boundary v, w e) := by
  let g (v : Corner) (b : Bool) := ∏ e : Link, if e ∈ boundary v then w e ^ bit b else 1
  have hg (v : Corner) : 1 + ∏ e ∈ boundary v, w e = ∑ b : Bool, g v b := by
    simp [g,bit,add_comm]
  simp_rw [hg]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro r _
  unfold g
  rw [prod_comm]
  apply prod_congr rfl
  intro e _
  rw [boundary_prod e (fun v => w e ^ bit (r v)),← pow_add]
  rfl

theorem expected_sum {D : ℕ} (hd : 2 ≤ D) (w : Link → ℝ) :
    ∑ k ∈ distances D, monomial w k * expected k =
      ∏ v : Corner, (1 + ∏ e ∈ boundary v, w e) := by
  simp only [expected,mul_ite,mul_one,mul_zero]
  rw [← sum_filter,← radial_expansion]
  symm
  apply sum_bij (fun r _ => radial r)
  · exact fun r _ => mem_filter.mpr ⟨radial_mem hd r,r,rfl⟩
  · exact fun _ _ _ _ h => radial_inj h
  · intro k hk
    obtain ⟨r,hr⟩ := (mem_filter.mp hk).2
    exact ⟨r,mem_univ _,hr.symm⟩
  · exact fun _ _ => rfl

open Filter Topology

theorem four_point {ι : Type} {f : Filter ι} (F : ι → Type)
    [∀ i, Field (F i)] [∀ i, Fintype (F i)]
    (W : ι → Type) [∀ i, AddCommGroup (W i)] [∀ i, Module (F i) (W i)] [∀ i, Fintype (W i)]
    {l : Weights} {D : ℕ} (hdim : ∀ i, finrank (F i) (W i) = D) (hD : 4 ≤ D)
    (hd : l.threshold < D) (hq : Tendsto (fun i => (Fintype.card (F i) : ℝ)) f atTop)
    (w : Link → ℝ) :
    Tendsto (fun i => rankSum (F i) (W i) l w) f
      (𝓝 (∏ v : Corner, (1 + ∏ e ∈ boundary v, w e))) := by
  simp_rw [rankSum_eq,hdim]
  rw [← expected_sum (D := D) (by omega) w]
  exact tendsto_finsetSum _ fun k _ => (weighted_limit F W hdim hD hd hq k).const_mul _

end Four
end
end HG.KNRS.Tetra
end KNRSMod98

-- Module 99: Projects.HG.KNRS.DiagonalRank
section KNRSMod99
/-! # Counting nonzero entries of an orthogonal diagonal -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable [Fintype K] [Fintype V] {ι : Type} [Fintype ι]
  {b : Basis ι K V} {B : Sym K V}

theorem coordinate_count (a : ι → K) :
    (∑ x : ι → K, if ∀ i, x i * a i = 0 then 1 else 0 : ℕ) =
      Fintype.card K ^ #{i | a i = 0} := by
  have h (i : ι) : (∑ x : K, if x * a i = 0 then 1 else 0 : ℕ) =
      if a i = 0 then Fintype.card K else 1 := by
    by_cases hi : a i = 0 <;> simp [mul_eq_zero,hi]
  calc
    _ = ∏ i : ι, ∑ x : K, if x * a i = 0 then (1:ℕ) else 0 := by
      rw [Fintype.prod_sum (fun i x => if x * a i = 0 then (1:ℕ) else 0)]
      simp only [prod_boole,mem_univ,forall_const]
    _ = _ := by simp_rw [h]; rw [← prod_filter,prod_const]

theorem diagonal_nullity (hb : B.val.IsOrthoᵢ b) :
    finrank K (LinearMap.ker B.val) = #{i | B.val (b i) (b i) = 0} := by
  apply Nat.pow_right_injective (Fintype.one_lt_card (α := K))
  letI : Fintype (LinearMap.ker B.val) := Fintype.ofFinite _
  calc
    _ = Fintype.card (LinearMap.ker B.val) := Module.card_eq_pow_finrank.symm
    _ = ∑ x : V, if x ∈ LinearMap.ker B.val then (1:ℕ) else 0 := by
      rw [sum_boole,Nat.cast_id]
      exact Fintype.card_subtype (fun x => x ∈ LinearMap.ker B.val)
    _ = ∑ x : ι → K, if ∀ i, x i * B.val (b i) (b i) = 0 then (1:ℕ) else 0 := by
      rw [← Equiv.sum_comp b.equivFun.toEquiv
        (fun x => if ∀ i, x i * B.val (b i) (b i) = 0 then (1:ℕ) else 0)]
      simp only [diagonal_ker hb,LinearEquiv.coe_toEquiv]
    _ = _ := coordinate_count (fun i => B.val (b i) (b i))

theorem diagonal_rank (hb : B.val.IsOrthoᵢ b) :
    #{i | B.val (b i) (b i) ≠ 0} = rk B := by
  have h := rk_nullity B
  rw [diagonal_nullity hb, finrank_eq_card_basis b] at h
  have ht := card_filter_add_card_filter_not (s := univ) (fun i => B.val (b i) (b i) = 0)
  rw [card_univ] at ht
  exact Nat.add_left_cancel (ht.trans ((Nat.add_comm _ _).trans h).symm)

end
end HG.KNRS.Tetra
end KNRSMod99

-- Module 100: Projects.HG.KNRS.ScalarSums
section KNRSMod100
/-! # A pair of scalar quadratic sums, for either sign

Pair the phases with their negatives, so no choice of square root or sign
of a Gauss sum is needed. A nonsquare twist reverses precisely one factor.
-/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K]

def quadSum (ψ : AddChar K ℂ) (a : K) := ∑ x : K, ψ (a * x^2)

theorem square_fibres (hK : ringChar K ≠ 2) (f : K → ℂ) :
    (∑ x : K, f (x^2)) = ∑ z, ((quadraticChar K z : ℂ) + 1) * f z := by
  calc
    _ = ∑ x : K, ∑ z, if x^2 = z then f z else 0 := by simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      rw [← sum_filter, sum_const,nsmul_eq_mul]
      congr 1
      have h := congrArg (fun n : ℤ => (n:ℂ)) (quadraticChar_card_sqrts hK z)
      simpa only [Int.cast_natCast,Int.cast_add,Int.cast_one,Set.toFinset_setOf] using h

theorem scaled_cancel (ψ : AddChar K ℂ) (hψ : ψ ≠ 0) {a : K} (ha : a ≠ 0) :
    ∑ x, ψ (a*x) = 0 := by
  rw [show (∑ x, ψ (a*x)) = ∑ x, ψ x from
    Equiv.sum_comp (Equiv.mulLeft₀ a ha) ψ,AddChar.sum_eq_ite,if_neg hψ]

theorem nonsquare_twist (hK : ringChar K ≠ 2) (ψ : AddChar K ℂ) (hψ : ψ ≠ 0)
    {u : K} (hu : quadraticChar K u = -1) {a : K} (ha : a ≠ 0) :
    quadSum ψ (a*u) = -quadSum ψ a := by
  have hu0 : u ≠ 0 := by intro h; rw [h] at hu; simp at hu
  have h := square_fibres hK (fun z => ψ (a*u*z))
  have k := square_fibres hK (fun z => ψ (a*z))
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ u hu0)
    (fun z => ((quadraticChar K z : ℂ) + 1) * ψ (a*z))] at k
  apply eq_neg_of_add_eq_zero_left
  unfold quadSum
  rw [h,k,← sum_add_distrib]
  calc
    _ = ∑ z, (2:ℂ) * ψ (a*u*z) := by
      apply sum_congr rfl
      intro z _
      change _ + (((quadraticChar K (u*z)) : ℂ) + 1) * ψ (a*(u*z)) = _
      rw [map_mul (quadraticChar K) u z,hu,Int.cast_mul,Int.cast_neg,Int.cast_one,← mul_assoc a u z]
      ring
    _ = 0 := by rw [← mul_sum,scaled_cancel ψ hψ (mul_ne_zero ha hu0),mul_zero]

def plusMinus (h2 : (2:K) ≠ 0) : (K × K) ≃ (K × K) where
  toFun x := (x.1+x.2,x.1-x.2)
  invFun x := ((x.1+x.2)/2,(x.1-x.2)/2)
  left_inv x := by ext <;> dsimp <;> field_simp <;> ring
  right_inv x := by ext <;> dsimp <;> field_simp <;> ring

theorem opposite_product (h2 : (2:K) ≠ 0) (ψ : AddChar K ℂ) (hψ : ψ ≠ 0)
    {a : K} (ha : a ≠ 0) :
    quadSum ψ a * quadSum ψ (-a) = Fintype.card K := by
  let f (z : K × K) := ψ (a*z.1*z.2)
  have he : quadSum ψ a * quadSum ψ (-a) = ∑ p, f p := by
    rw [← Equiv.sum_comp (plusMinus h2) f,Fintype.sum_prod_type]
    unfold quadSum
    rw [Fintype.sum_mul_sum]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    rw [← AddChar.map_add_eq_mul]
    change ψ _ = ψ (a*(x+y)*(x-y))
    congr 1
    ring
  rw [he,Fintype.sum_prod_type,sum_eq_single (0:K)]
  · simp [f]
  · intro x _ hx
    exact scaled_cancel ψ hψ (mul_ne_zero ha hx)
  · simp

theorem twisted_product (h2 : (2:K) ≠ 0) (hK : ringChar K ≠ 2)
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 0) {u : K} (hu : quadraticChar K u = -1)
    {a : K} (ha : a ≠ 0) :
    quadSum ψ a * quadSum ψ (-a*u) = -(Fintype.card K : ℂ) := by
  rw [nonsquare_twist hK ψ hψ hu (neg_ne_zero.mpr ha), mul_neg,
    opposite_product h2 ψ hψ ha]

end
end HG.KNRS.Tetra
end KNRSMod100
