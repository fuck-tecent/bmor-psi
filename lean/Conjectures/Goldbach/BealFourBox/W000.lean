import Mathlib
import Conjectures.Goldbach.BealFourBox.B000
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.WindowPrice.Test
section
section
noncomputable section
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators
namespace OAI.NumberTheory.Beal.WindowPrice
open Cone
def psi (z : ℝ) : ℝ :=
  (1 - Real.eulerMascheroniConstant - Real.log (1-z) - z * Real.log z / (1-z)) / 2
section
variable (K : Type) [Field K] [NumberField K] {X : Type} (A : Env X)
structure Tap where
  cut : Cut
  x : X → 𝓞 K
  typed : A.Typed cut.I x
  m : ℕ
structure Win where
  cut : Cut
  x : X → 𝓞 K
  typed : A.Typed cut.I x
  d : 𝓞 K
  ne : d ≠ 0
  tau : ℝ
  nonneg : 0 ≤ tau
inductive Cmd where
  | tap (t : Tap K A)
  | win (w : Win K A) (D : Band)
abbrev Test := Multiset (Cmd K A × ℝ)
end
variable {K : Type} [Field K] [NumberField K] {X Y : Type} {A : Env X} {E : Env Y}
def Win.marker (I : Sector) (x : X → 𝓞 K) (tx : A.Typed I x) : Win K A :=
  ⟨.full I, x, tx, 1, one_ne_zero, 0, le_rfl⟩
def Tap.pull {f : Y → X} (hf : E.Local A f) (t : Tap K A) : Tap K E :=
  {t with x := t.x ∘ f, typed := t.typed.comp hf}
def Win.pull {f : Y → X} (hf : E.Local A f) (w : Win K A) : Win K E :=
  {w with x := w.x ∘ f, typed := w.typed.comp hf}
@[simp] def Cmd.pull {f : Y → X} (hf : E.Local A f) : Cmd K A → Cmd K E
  | .tap t => .tap (t.pull hf)
  | .win w D => .win (w.pull hf) D
def Win.rms [Finite X] (w : Win K A) : ℝ :=
  letI := Fintype.ofFinite X
  Real.log ((if w.cut.J = w.cut.I then (1 : ℝ) else 3) + Real.exp (2*w.tau) *
    (𝔼 σ : K →+* ℂ, 𝔼 x, ‖σ ((w.x x : K) / w.d)‖ ^ 2)) / 2
@[simp] def Cmd.fee [Finite X] : Cmd K A → ℝ
  | .tap _ => 0
  | .win w D => w.cut.I.mass * D.width * (psi (D.lo / D.hi) + w.rms)
@[simp] def Cmd.discount : Cmd K A → ℝ
  | .tap _ => 0
  | .win w D => w.tau / D.hi
namespace Test
def run (c : Cmd K A) (h : ℝ) : Test K A := {(c, h)}
abbrev tap (t : Tap K A) : ℝ → Test K A := run (.tap t)
abbrev win (w : Win K A) (D : Band) : ℝ → Test K A := run (.win w D)
def pull {f : Y → X} (hf : E.Local A f) : Test K A →+ Test K E :=
  Multiset.mapAddMonoidHom fun ch => (ch.1.pull hf, ch.2)
def scale (g : ℝ) : Test K A →+ Test K A :=
  Multiset.mapAddMonoidHom fun ch => (ch.1, g * ch.2)
def discount (κ : ℝ) : Test K A →+ Test K A :=
  Multiset.mapAddMonoidHom fun ch => (ch.1, ch.2 - κ * ch.1.discount)
def fee [Finite X] : Test K A →+ ℝ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun ch => ch.1.fee)
def All (p : Win K A → Prop) (t : Test K A) : Prop :=
  ∀ w D h, (.win w D, h) ∈ t → p w
abbrev Taps : Test K A → Prop := All (fun _ => False)
abbrev Pure : Test K A → Prop := All (fun w => w.d = 1 ∧ w.tau = 0)
abbrev Covered (s : Finset (FinPlace K)) : Test K A → Prop :=
  All (fun w => ∀ v : FinPlace K, v ∉ s → v.abv w.d = 1)
omit [NumberField K] in
@[simp] theorem pull_run {f : Y → X} (hf : E.Local A f) (c : Cmd K A) (h : ℝ) :
    (run c h).pull hf = run (c.pull hf) h := by simp [run, pull]
@[simp] theorem fee_run [Finite X] (c : Cmd K A) (h : ℝ) :
    (run c h).fee = c.fee := by simp [run, fee]
variable (t t' : Test K A)
section
omit [NumberField K]
theorem induct {p : Test K A → Prop} (t : Test K A)
    (zero : p 0) (run : ∀ c h, p (run c h)) (add : ∀ a b, p a → p b → p (a+b)) : p t := by
  induction t using Multiset.induction_on with
  | empty => exact zero
  | cons ch t ih =>
    rw [← Multiset.singleton_add]
    exact add _ _ (run ch.1 ch.2) ih
theorem induct2 {p : Test K A → Prop} (t : Test K A)
    (zero : p 0) (tap : ∀ x h, p (tap x h)) (win : ∀ x D h, p (win x D h))
    (add : ∀ a b, p a → p b → p (a+b)) : p t := by
  refine induct t zero ?_ add
  rintro (x|w) h
  · exact tap _ _
  · exact win _ _ _
@[simp] theorem scale_run (g : ℝ) (c : Cmd K A) (h : ℝ) :
    (run c h).scale g = run c (g*h) := by simp [run, scale]
@[simp] theorem discount_run (κ : ℝ) (c : Cmd K A) (h : ℝ) :
    (run c h).discount κ = run c (h - κ*c.discount) := by simp [run, discount]
@[simp] theorem scale_one : t.scale 1 = t := by
  induction t using induct <;> simp_all
theorem scale_scale (g h : ℝ) : (t.scale g).scale h = t.scale (h*g) := by
  induction t using induct <;> simp_all [mul_assoc]
theorem pull_scale {f : Y → X} (hf : E.Local A f) (g : ℝ) :
    (t.scale g).pull hf = (t.pull hf).scale g := by
  induction t using induct <;> simp_all
variable (p : Win K A → Prop)
@[simp] theorem all_zero : All p 0 := by simp [All]
@[simp] theorem all_tap (c : Tap K A) (h : ℝ) : (tap c h).All p := by
  simp [All, tap, run]
@[simp] theorem all_win (w : Win K A) (D : Band) (h : ℝ) :
    (win w D h).All p ↔ p w := by
  simp [All, win, run]
  exact ⟨fun e => e _ _ _ rfl rfl rfl, by rintro a _ _ _ rfl _ _; exact a⟩
@[simp] theorem all_add : (t + t').All p ↔ t.All p ∧ t'.All p := by
  simp [All, or_imp, forall_and]
@[simp] theorem all_sum {ι : Type*} (s : Finset ι) (f : ι → Test K A) :
    (∑ i ∈ s, f i).All p ↔ ∀ i ∈ s, (f i).All p := by
  induction s using Finset.induction_on <;> simp_all
@[simp] theorem all_scale (g : ℝ) : (t.scale g).All p ↔ t.All p := by
  induction t using induct2 <;> simp_all
@[simp] theorem all_discount (κ : ℝ) : (t.discount κ).All p ↔ t.All p := by
  induction t using induct2 <;> simp_all
variable {t}
theorem Taps.pure (ht : t.Taps) : t.Pure :=
  fun _ _ _ h => (ht _ _ _ h).elim
theorem Pure.discount (ht : t.Pure) (κ : ℝ) : t.discount κ = t := by
  induction t using induct2 <;> simp_all
end
@[simp] theorem fee_scale [Finite X] (g : ℝ) : (t.scale g).fee = t.fee := by
  induction t using induct <;> simp_all
variable {t}
theorem Pure.covered (ht : t.Pure) (s : Finset (FinPlace K)) : t.Covered s := by
  intro w D h hmem v _
  simp [(ht w D h hmem).1]
theorem Taps.fee [Finite X] (ht : t.Taps) : t.fee = 0 := by
  induction t using induct2 <;> simp_all
end Test
end OAI.NumberTheory.Beal.WindowPrice
end
end
end

-- OAI.NumberTheory.Beal.WindowPrice.TestPrice
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice
open Cone
structure TestPrice (K : Type) [Field K] where
  cost {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A) : ℝ
namespace TestPrice
variable {K : Type} [Field K] {b b' : TestPrice K}
inductive Aff : (TestPrice K → ℝ) → Prop where
  | const (c : ℝ) : Aff (fun _ => c)
  | cost {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A) :
      Aff (fun b => b.cost t)
  | add {f g} : Aff f → Aff g → Aff (fun b => f b + g b)
  | const_mul (c : ℝ) {f} : Aff f → Aff (fun b => c * f b)
structure Transfer (b : TestPrice K) {ι : Sort*} (c : ι → TestPrice K) : Prop where
  le {f g} : Aff f → Aff g → (∀ i, f (c i) ≤ g (c i)) → f b ≤ g b
variable {f g : TestPrice K → ℝ}
theorem Aff.neg (hf : Aff f) : Aff (fun b => -f b) := by
  simpa only [neg_one_mul] using hf.const_mul (-1)
theorem Aff.sub (hf : Aff f) (hg : Aff g) : Aff (fun b => f b - g b) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg
theorem Aff.mul_const (hf : Aff f) (c : ℝ) : Aff (fun b => f b * c) := by
  simpa only [mul_comm c] using hf.const_mul c
theorem Aff.div_const (hf : Aff f) (c : ℝ) : Aff (fun b => f b / c) := by
  simpa only [div_eq_mul_inv] using hf.mul_const c⁻¹
theorem Aff.sum {ι : Type*} (s : Finset ι) {f : TestPrice K → ι → ℝ}
    (hf : ∀ i ∈ s, Aff (fun b => f b i)) :
    Aff (fun b => ∑ i ∈ s, f b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Aff.const (K:=K) 0)
  | insert i s h ih =>
    simp only [Finset.sum_insert h]
    exact (hf i (by simp)).add (ih fun j hj => hf _ (by simp [hj]))
variable {ι : Sort*} {c : ι → TestPrice K}
theorem Transfer.eq (h : Transfer b c) (hf : Aff f) (hg : Aff g)
    (he : ∀ i, f (c i) = g (c i)) : f b = g b :=
  le_antisymm (h.le hf hg fun i => (he i).le) (h.le hg hf fun i => (he i).ge)
theorem Transfer.nonempty (h : Transfer b c) : Nonempty ι := by
  by_contra! hempty
  exact not_le_of_gt zero_lt_one (h.le (.const 1) (.const 0) (by simp))
theorem transfer_of_eq (i : ι) (e : b = c i) : Transfer b c :=
  ⟨fun _ _ h => e.symm ▸ h i⟩
theorem Transfer.trans {ι' : Sort*} {d : ι' → TestPrice K} (h : Transfer b c)
    (h' : ∀ i, Transfer (c i) d) : Transfer b d :=
  ⟨fun hf hg e => h.le hf hg fun i => (h' i).le hf hg e⟩
theorem Transfer.reindex {ι' : Sort*} {d : ι' → TestPrice K} (h : Transfer b c)
    (g : ι → ι') (he : ∀ i, c i = d (g i)) : Transfer b d :=
  h.trans fun i => transfer_of_eq (g i) (he i)
theorem ext (e : ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (t : Test K A), b.cost t = b'.cost t) : b = b' := by
  cases b; cases b'
  congr
  funext X _ _ A t
  exact e t
def SameTaps (b b' : TestPrice K) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X} {t : Test K A}, t.Taps →
    b.cost t = b'.cost t
end TestPrice
end OAI.NumberTheory.Beal.WindowPrice
end
end
end
