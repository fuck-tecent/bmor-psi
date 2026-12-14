import Mathlib.NumberTheory.NumberField.Basic
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ClockFormula

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/CoreTest.lean -/
section

/- # Core of a tag test

We pair a virtual spectral algebra with reduction and a map from the
algebra of label functions. Reduction here can incorporate applying
a field automorphism (e.g. inverse Frobenius of the chosen place), so
there's a single ring map to apply before using the algebra. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField

open OAI.NumberTheory.Transcendence.Tensor (Plane)

/- Data for testing tags (apart from the scale parameters). -/
structure CoreTest (K : Type) [Field K] [NumberField K]
    {k : Type} [Field k] {m : ℕ} (A : SpectralAlgebra k m) (E : Type) where
  /- Reduction, possibly with automorphism. -/
  red : 𝓞 K →+* k
  /- Map to the virtual algebra from label functions. -/
  φ : (E → k) →ₐ[k] A

namespace CoreTest

variable {K k : Type} [Field K] [NumberField K] [Field k] {m : ℕ}
variable {A : SpectralAlgebra k m} {E : Type} (t : CoreTest K A E)

/- Interpret an integral signal in the virtual spectral algebra. -/
def eval : (E → 𝓞 K) →+* A :=
  t.φ.toRingHom.comp (RingHom.pi fun e => t.red.comp (Pi.evalRingHom _ e))

/- First initial condition in a tag test (r:admissible). As for low holdings,
we allow the convex-deterministic closure of literal holdings. -/
def Available (V : View Plane E) : Prop :=
  ∀ ⦃u : Plane⦄ ⦃x : E → k⦄, V.center.Holds u x →
    ∀ ⦃P : Momentum⦄, ((3 / 4 : ℝ) : EReal) < P.coord u →
      A.Pass m (t.φ x) P

lemma eval_apply (x : E → 𝓞 K) : t.eval x = t.φ (t.red ∘ x) := rfl

lemma eval_const (c : 𝓞 K) : t.eval (fun _ => c) = algebraMap k A (t.red c) :=
  t.φ.commutes (t.red c)

lemma eval_smul (c : 𝓞 K) (x : E → 𝓞 K) :
    t.eval (c • x) = (t.red c) • t.eval x := by
  change t.eval ((fun _ => c) * x) = _
  rw [map_mul, eval_const, Algebra.smul_def]

variable {F : Type}

/- Restrict a test from extended labels to base labels along a
projection. -/
def project (f : E → F) : CoreTest K A F where
  red := t.red
  φ := t.φ.comp (AlgHom.pi (fun e => Pi.evalAlgHom k _ (f e)))

@[simp]
lemma project_eval (f : E → F) (x : F → 𝓞 K) :
    (t.project f).eval x = t.eval (x ∘ f) := rfl

variable {t : CoreTest K A E} {V : View Plane E}

/- Apply availability to an integral signal. -/
lemma Available.pass (h : t.Available V) {u : Plane} {x : E → 𝓞 K}
    (hx : V.center.Holds u x)
    {P : Momentum} (hP : ((3 / 4 : ℝ) : EReal) < P.coord u) :
    A.Pass m (t.eval x) P :=
  h (hx.map t.red) hP

/- Restrict availability to base labels. -/
lemma Available.project (h : t.Available V) {W : View Plane F} {f : E → F}
    (hf : W.comap f ≤ V.center) : (t.project f).Available W :=
  fun _ _ hx _ hP => h (hx.pull_center hf) hP

lemma Available.mono (h : t.Available V) {W : View Plane E} (hw : W ≤ V.center) :
    t.Available W :=
  fun _ _ hx _ hP => h (hx.pull_center (f := id) hw) hP

end CoreTest
end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/LowSignal.lean -/
section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Primes MeasureTheory

variable {K : Type} [Field K] [NumberField K]

/- Data of a low signal. -/
structure Low (Q : DigitPrime K) (E : Type) where
  /- Signal itself, indexed by labels. -/
  x : E → 𝓞 K
  /- Log width bound. -/
  h : ℝ
  /- Holding polytope. -/
  cell : Cell
  /- Frequency band. -/
  S : Band
  /- Frequency lower bound. -/
  s : ℝ
  /- Depth of destination (positive). -/
  v : ℝ
  h_nonneg : 0 ≤ h
  width (e : E) : WidthLE (x e) h
  fundamental : S.Fundamental Q.q
  s_pos : 0 < s
  s_le {f : ℝ} : f ∈ S.carrier → s ≤ f
  v_pos : 0 < v

variable {Q : DigitPrime K} {E ι : Type}

namespace Low

variable (a : Low Q E)

/- Destination of residue copy. -/
def dest : Plane := a.v • axis

/- Residue copied there. -/
def res : E → ZMod Q.q := Q.res ∘ a.x

/- Charged cost for copying this residue. -/
def charge : ℝ :=
  (Real.log Q.q) * ∫ P : Plane, max (a.v * P 0 - a.cell.support P) 0 ∂angular

/- Weighted angular budget term. -/
def budget : ℝ :=
  (1 + a.h) / a.s *
    ((∫ P : Plane, max (2 * a.v * P 0 - a.cell.support P) 0 ∂angular) / a.v)

/- Pull back a low signal along a map on labels. -/
def comap {E' : Type} (f : E' → E) : Low Q E' :=
  { a with x := a.x ∘ f, width := fun e => a.width (f e) }

end Low

/- View after low residue copies. -/
def View.withLows (V : View Plane E) [Finite ι] (lows : ι → Low Q E) : View Plane E :=
  V ⊔ View.join (fun i => View.copy (lows i).dest (lows i).res)

/- Total low charge. -/
def charge [Fintype ι] (lows : ι → Low Q E) : ℝ :=
  ∑ i, (lows i).charge

/- Bounds on the low signals in an `n`-lane configuration. -/
structure LowOK (V : View Plane E) (n : ℕ) [Fintype ι] (lows : ι → Low Q E)
    (M B : ℝ) : Prop where
  holds (i : ι) : V.center.HoldsOn (lows i).cell (lows i).x
  budget : ∑ i, (lows i).budget ≤ n * M
  card : Fintype.card ι ≤ n * B
  v_le (i : ι) : (lows i).v ≤ B
  inv_s_le (i : ι) : (lows i).s⁻¹ ≤ B
  card_S_le (i : ι) : (lows i).S.card ≤ B

namespace Low

variable (a : Low Q E) {E' : Type} (f : E' → E)

lemma charge_nonneg : 0 ≤ a.charge := by
  apply mul_nonneg
  · exact Real.log_nonneg (by exact_mod_cast Q.prime_q.one_lt.le)
  · exact integral_nonneg (fun _ => le_max_right ..)

lemma budget_nonneg : 0 ≤ a.budget :=
  mul_nonneg
    (div_nonneg (add_nonneg zero_le_one a.h_nonneg) a.s_pos.le)
    (div_nonneg (integral_nonneg (fun _ => le_max_right ..)) a.v_pos.le)

@[simp] lemma x_comap : (a.comap f).x = a.x ∘ f := rfl
@[simp] lemma h_comap : (a.comap f).h = a.h := rfl
@[simp] lemma cell_comap : (a.comap f).cell = a.cell := rfl
@[simp] lemma S_comap : (a.comap f).S = a.S := rfl
@[simp] lemma s_comap : (a.comap f).s = a.s := rfl
@[simp] lemma v_comap : (a.comap f).v = a.v := rfl
@[simp] lemma dest_comap : (a.comap f).dest = a.dest := rfl
@[simp] lemma res_comap : (a.comap f).res = a.res ∘ f := rfl
@[simp] lemma charge_comap : (a.comap f).charge = a.charge := rfl
@[simp] lemma budget_comap : (a.comap f).budget = a.budget := rfl

end Low

@[simp]
lemma charge_comap [Fintype ι] (lows : ι → Low Q E) {E' : Type} (f : E' → E) :
    charge (fun i => (lows i).comap f) = charge lows := rfl

namespace LowOK
variable [Fintype ι] {lows : ι → Low Q E} {V : View Plane E} {M B : ℝ} {n : ℕ}

lemma mono (h : LowOK V n lows M B) {M' B' : ℝ} (hM : M ≤ M') (hB : B ≤ B') :
    LowOK V n lows M' B' where
  holds := h.holds
  budget := h.budget.trans (by gcongr)
  card := h.card.trans (by gcongr)
  v_le i := (h.v_le i).trans hB
  inv_s_le i := (h.inv_s_le i).trans hB
  card_S_le i := (h.card_S_le i).trans hB

/- Extend the estimates after pulling back low signals to any extended label context. -/
lemma pull (h : LowOK V n lows M B) {E' : Type} {f : E' → E} {W : View Plane E'}
    (hw : V.comap f ≤ W.center) :
    LowOK W n (fun i => (lows i).comap f) M B where
  holds i := (h.holds i).pull_center hw
  budget := h.budget
  card := h.card
  v_le := h.v_le
  inv_s_le := h.inv_s_le
  card_S_le := h.card_S_le

lemma mono_view (h : LowOK V n lows M B) {W : View Plane E}
    (hw : V ≤ W.center) : LowOK W n lows M B :=
  h.pull (f := id) hw

end LowOK

namespace View

variable (V : View Plane E) [Finite ι] (lows : ι → Low Q E)

@[simp]
lemma rel_withLows (u : Plane) (x y : E) :
    (V.withLows lows).rel u x y ↔
      V.rel u x y ∧ (∀ i, u = (lows i).dest → (lows i).res x = (lows i).res y) :=
  Iff.rfl

lemma le_withLows : V ≤ V.withLows lows :=
  le_sup_left

lemma has_withLows (i : ι) :
    (V.withLows lows).Has (lows i).dest (lows i).res :=
  fun _ _ h => h.2 i rfl

lemma comap_withLows {E' : Type} (f : E' → E) :
    (V.withLows lows).comap f = (V.comap f).withLows (fun i => (lows i).comap f) :=
  rfl

lemma sup_withLows (W : View Plane E) :
    V ⊔ W.withLows lows = (V ⊔ W).withLows lows :=
  (sup_assoc ..).symm

lemma withLows_sup (W : View Plane E) :
    V.withLows lows ⊔ W = (V ⊔ W).withLows lows :=
  sup_right_comm ..

lemma center_withLows :
    (V.withLows lows).center = V.center.withLows lows :=
  withLows_sup ..

variable {V}

lemma withLows_mono {W : View Plane E} (h : V ≤ W) :
    V.withLows lows ≤ W.withLows lows :=
  sup_le_sup h le_rfl

end View

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/TagTest.lean -/
section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Primes

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}

/- Data of a tag test. -/
structure TagTest (Q : DigitPrime K) (s : Scale Q.q sa)
    {k : Type} [Field k] (A : SpectralAlgebra k s.m) (E : Type)
    extends CoreTest K A E where
  q_ne : (Q.q : k) ≠ 0
  l : ℝ
  mem : l ∈ s.core.carrier

variable {Q : DigitPrime K} {s : Scale Q.q sa}
variable {k : Type} [Field k] {A : SpectralAlgebra k s.m} {E ι : Type}

/- Initial conditions. -/
structure TagTest.Good (t : TagTest Q s A E)
    (V : View Plane E) (lows : ι → Low Q E) : Prop where
  available : t.toCoreTest.Available V
  low (i : ι) {P : Momentum} {f : ℝ}
    (h : P.s = (f : EReal))
    (hmem : t.l * f ∈ (lows i).S.carrier)
    (hgap : ((3 / 4 : ℝ) : EReal) < P.coord (lows i).dest) :
    A.Pass 1 (t.eval (lows i).x) P

namespace TagTest

variable {F : Type}

/- Restrict a test to base labels. -/
def project (t : TagTest Q s A E) (f : E → F) : TagTest Q s A F where
  toCoreTest := t.toCoreTest.project f
  q_ne := t.q_ne
  l := t.l
  mem := t.mem

@[simp] lemma project_l (t : TagTest Q s A E) (f : E → F) : (t.project f).l = t.l := rfl

@[simp] lemma project_toCoreTest (t : TagTest Q s A E) (f : E → F) :
    (t.project f).toCoreTest = t.toCoreTest.project f := rfl

variable {t : TagTest Q s A E} {f : E → F} {V : View Plane E} {W : View Plane F}
variable {lows : ι → Low Q E}

/- Initial conditions inherited if each low signal of the base system occurs
in the extension (and the views are compatible). -/
lemma Good.project_of_mem (h : t.Good V lows)
    (hf : W.comap f ≤ V.center) {ι' : Type} {base : ι' → Low Q F}
    (hlows : ∀ i, ∃ j, lows j = (base i).comap f) :
    (t.project f).Good W base where
  available := h.available.project hf
  low i := by
    obtain ⟨j, hj⟩ := hlows i
    intro P r hr hmem hgap
    have claim := h.low j hr
    rw [hj] at claim
    exact claim hmem hgap

lemma Good.project {base : ι → Low Q F} (h : t.Good V (fun i => (base i).comap f))
    (hf : W.comap f ≤ V.center) : (t.project f).Good W base :=
  h.project_of_mem hf (fun i => ⟨i, rfl⟩)

lemma Good.mono (h : t.Good V lows) {V' : View Plane E} (hV : V' ≤ V.center) :
    t.Good V' lows where
  available := h.available.mono hV
  low := h.low

end TagTest
end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/Gain.lean -/
section

/- # Finite comparison interface

* `Admissible`: as r:admissible with parameters explicit at a single
  scale; see also variations noted in the low and test definitions.
* `gain`: normalized excess price (r:normalized).
* `UnboundedGain`: quantified existence of the geometric construction
  with arbitrarily large gain.
* `GainLowerBound` supplies the lower bound used to deduce the critical line.

These configurations are of twofold interest. On the construction
side of the comparison we want `UnboundedGain` when the digit prime
is sufficiently large. On the arithmetic side we want an eventual
upper bound on `gain` (at fixed size parameter) under the prime
excess assumption. We will use the **same** fixed pair of prices
on both sides. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Primes NumberField

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
variable {Q : DigitPrime K} {E ι : Type} {n : ℕ}

/- Final output site. -/
def finalSite : Plane := (1 / 100 : ℝ) • axis

/- `T⁺` as a view. Add low residues, then outputs (combined as a tuple at
the final site). As always we use this as a centered label tensor. -/
def View.withFinal (V : View Plane E) [Finite ι] (lows : ι → Low Q E)
    (y : Fin n → E → 𝓞 K) : View Plane E :=
  V.withLows lows ⊔ View.copy finalSite (fun e i => y i e)

/- Admissibility for low signals indexed by `ι`, outputs in `n` lanes,
centered label view `V` on `E`. We always use finite nonempty `E`,
positive `n`, though not needed as parameters in the definition itself.
`C` is a size parameter, uniform across scales in final uses.

Following the paper:
* `b` takes the role of `m^ξ`.
* We specify a uniform error allowance of the form
  constant times `sqrt(log m)` in the output height. -/
structure Admissible (Q : DigitPrime K) (s : Scale Q.q sa) (C : ℕ)
    (V : View Plane E) [Fintype ι] (lows : ι → Low Q E) (y : Fin n → E → 𝓞 K) : Prop where
  low : LowOK V n lows ((s.m : ℝ) ^ 2 * (s.b : ℝ) ^ 50) ((s.m : ℝ) ^ C)
  height (j : Fin n) (e : E) :
    WidthLE (y j e) (s.m * Q.c + C * Real.sqrt (Real.log s.m))
  tag {k : Type} [Field k] {A : SpectralAlgebra k s.m}
      (t : TagTest Q s A E) (good : t.Good V lows)
      (j : Fin n) (P : Momentum) (hP : P.s = 1) : A.Pass s.m (t.eval (y j)) P

/- Excess price per lane, to be compared between two bounds. -/
def gain [Finite E] (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (V : View Plane E) [Fintype ι] (lows : ι → Low Q E) (y : Fin n → E → 𝓞 K) : ℝ :=
  (J.center (V.withFinal lows y) - H.center V - charge lows) / n

/- Constructing an admissible example with growing gain per lane. -/
def UnboundedGain (Q : DigitPrime K) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) : Prop :=
  ∃ C : ℕ, ∀ R : ℝ, ∀ᶠ s in Scale.large Q.q sa,
    ∃ (E : Type) (_ : Finite E) (_ : Nonempty E)
      (ι : Type) (_ : Fintype ι) (n : ℕ) (_ : NeZero n)
      (V : View Plane E) (lows : ι → Low Q E) (y : Fin n → E → 𝓞 K),
      Admissible Q s C V lows y ∧ R ≤ gain H J V lows y

/- Target theorem on the constructive side. Relative to r:construction:

* Arbitrary number field; arbitrary pair of cold plane prices suffice here.
* Adjusted scales, low requirements and test (see definitions).
* We state arbitrarily large gain rather than an explicit growth rate. -/
def GainLowerBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (Q : DigitPrime K),
    1000000 ≤ Q.q → ∀ sa H J, UnboundedGain Q sa H J

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/Aperture.lean -/
section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open MeasureTheory

/- Aperture Ω. -/
def aperture : Set Plane :=
  {P | 0 < P 0 ∧ 2 * P 0 ≤ P 1 ∧ P 1 ≤ 3 * P 0}

/- Widened aperture Ω⁺. -/
def aperturePlus : Set Plane :=
  {P | 0 < P 0 ∧ 1.9 * P 0 ≤ P 1 ∧ P 1 ≤ 3.1 * P 0}

/- Aperture mass Δ. -/
def apertureMass : ℝ := ∫ P in aperture, P 0 ∂angular

/- Constraints (a:F) on an already nonnegative read profile. -/
structure ApertureProfile (F : Plane → ℝ) : Prop where
  le (P : Plane) : F P ≤ max (P 0) 0
  eqOn {P : Plane} : P ∈ aperture → F P = P 0
  outside {P : Plane} : P ∉ aperturePlus → F P = 0

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/DigitIndex.lean -/
section

/- # Digit index and precision

Scales use the integer parameter `b` in place of `m^ξ`, so no rounding
is needed for `N`. Precision and test depth as in a:digitprecision. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes

variable {q : ℕ} {sa : ScaleParams}

/- Cutoff for sharing, in digits. -/
def Primes.Scale.N (s : Scale q sa) : ℕ := s.m * s.b ^ 2

lemma Primes.Scale.m_le_N (s : Scale q sa) : s.m ≤ s.N :=
  Nat.le_mul_of_pos_right _ (pow_pos s.b_pos _)

lemma Primes.Scale.N_le (s : Scale q sa) : (s.N : ℝ) ≤ (s.m : ℝ) ^ 3 := by
  rw [Scale.N, Nat.cast_mul, Nat.cast_pow, pow_succ' _ 2]
  gcongr
  exact s.b_le_m

/- Index of a digit between multiplicity (inclusive) and cutoff (exclusive). -/

structure Digit (s : Scale q sa) where
  j : ℕ
  ge : s.m ≤ j
  lt : j < s.N
  deriving DecidableEq

namespace Digit

variable {s : Scale q sa}

theorem ext {a b : Digit s} (h : a.j = b.j) : a = b := by
  cases a
  cases b
  congr

/- Low digit (vs high). -/
def low (d : Digit s) : Prop := 2 * d.j < s.N

instance (d : Digit s) : Decidable d.low := inferInstanceAs (Decidable (_ < _))

/- Base for precision. -/
def r (d : Digit s) : ℝ :=
  if d.low then (s.m : ℝ) ^ 5 else s.N - (d.j : ℝ) + Real.log s.m

/- Precision. -/
def R (d : Digit s) : ℝ := d.r ^ 20

/- Test depth. -/
def τ (d : Digit s) : ℝ := (d.r ^ 10)⁻¹

variable (d : Digit s)

instance : Finite (Digit s) := by
  let f (d : Digit s) : Fin s.N := ⟨d.j, d.lt⟩
  apply Finite.of_injective f
  intro i j hij
  exact Digit.ext (congrArg Fin.val hij)

-- Install a canonical Fintype to avoid instance diamonds downstream.
instance : Fintype (Digit s) := Fintype.ofFinite _

lemma r_low (h : d.low) : d.r = (s.m : ℝ) ^ 5 :=
  ite_eq_left h

lemma R_low (h : d.low) : d.R = (s.m : ℝ) ^ 100 := by
  rw [R, d.r_low h, ← pow_mul]

lemma r_high (h : ¬ d.low) : d.r = s.N - (d.j : ℝ) + Real.log s.m :=
  ite_eq_right h

lemma r_lower : 1 + Real.log s.m ≤ d.r := by
  by_cases h : d.low
  · rw [d.r_low h]
    have hm : (1 : ℝ) ≤ s.m := by exact_mod_cast s.m_pos
    calc
      _ ≤ (s.m : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hm)]
      _ ≤ _ := le_self_pow₀ hm (by decide)
  · rw [d.r_high h]
    exact add_le_add_left
      (le_sub_iff_add_le.mpr (by rw [add_comm]; exact_mod_cast d.lt))
      _

lemma r_upper : d.r ≤ (s.m : ℝ) ^ 5 := by
  by_cases h : d.low
  · exact (d.r_low h).le
  rw [d.r_high h]
  have hm : (1 : ℝ) ≤ s.m := by exact_mod_cast s.m_pos
  calc
    _ ≤ (s.N : ℝ) := by
      have : (s.m : ℝ) ≤ d.j := by exact_mod_cast d.ge
      linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hm)]
    _ ≤ (s.m : ℝ) ^ 3 := s.N_le
    _ ≤ _ := pow_le_pow_right₀ hm (by decide)

lemma one_le_r : 1 ≤ d.r := by
  have hm : (1 : ℝ) ≤ s.m := by exact_mod_cast s.m_pos
  exact (le_add_of_nonneg_right (Real.log_nonneg hm)).trans d.r_lower

lemma r_pos : 0 < d.r := zero_lt_one.trans_le d.one_le_r

lemma R_lower : (1 + Real.log s.m) ^ 20 ≤ d.R := by
  have hm : (1 : ℝ) ≤ s.m := by exact_mod_cast s.m_pos
  exact pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg hm)) d.r_lower _

lemma R_upper : d.R ≤ (s.m : ℝ) ^ 100 := by
  rw [R, show (100 : ℕ) = 5 * 20 from rfl, pow_mul]
  exact pow_le_pow_left₀ d.r_pos.le d.r_upper _

lemma one_le_R : 1 ≤ d.R := one_le_pow₀ d.one_le_r

lemma R_pos : 0 < d.R := zero_lt_one.trans_le d.one_le_R

lemma one_le_log_R : 1 ≤ Real.log d.R := by
  -- `r ≥ 3/2`; already `r^3 > e`.
  have hm : (2 : ℝ) ≤ s.m := by exact_mod_cast s.m_ge
  have hlo := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  have hr : (3 : ℝ) / 2 ≤ d.r := by
    linarith [Real.log_le_log (by norm_num) hm, d.r_lower]
  have hr' := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3/2 by norm_num)
  rw [R, Real.log_pow]
  norm_num
  linarith [Real.log_le_log (by norm_num) hr]

lemma τ_pos : 0 < d.τ := inv_pos.mpr (pow_pos d.r_pos _)

lemma τ_le_one : d.τ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ d.one_le_r)

lemma τ_sq : d.τ ^ 2 = d.R⁻¹ := by
  rw [τ, inv_pow, ← pow_mul, R]

open Filter in
/- Precision tends to infinity uniformly in the digit. -/
lemma eventually_R_ge (x : ℝ) : ∀ᶠ s in Scale.large q sa, ∀ d : Digit s, x ≤ d.R := by
  filter_upwards [(Real.tendsto_log_atTop.comp Scale.tendsto_m_real).eventually
    (eventually_ge_atTop x)] with s hs d
  calc
    _ ≤ Real.log s.m := hs
    _ ≤ d.r := (le_add_of_nonneg_left zero_le_one).trans d.r_lower
    _ ≤ d.R := le_self_pow₀ d.one_le_r (by decide : (20 : ℕ) ≠ 0)

end Digit
end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/Saturation.lean -/
section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Primes NumberField

/- Standalone saturation of the read of the observable `o` reduced
modulo the digit prime. Use the joint (all lanes) normalized read cost.
We do a **single read in the product group**, sharing the whole vector;
this gives tuples of shares exactly as in separate reads and with
additive baseline. -/
def Saturation {K : Type} [Field K] [NumberField K] {E : Type} [Finite E]
    (Q : DigitPrime K) (J : ColdPrice (ZMod Q.q)) (C : ℕ)
    {sa : ScaleParams} {s : Scale Q.q sa} (d : Digit s) (F : Profile)
    (V : View Plane E) {n : ℕ} (o : Fin n → E → 𝓞 K) : Prop :=
  n * (d.τ * apertureMass * Real.log Q.q - C / d.R) ≤
    J.readCost V (fun e i => Q.res (o i e)) (F.scale d.τ)

lemma Saturation.mono {K : Type} [Field K] [NumberField K] {E : Type} [Finite E]
    {Q : DigitPrime K} {J : ColdPrice (ZMod Q.q)} {C C' : ℕ}
    {sa : ScaleParams} {s : Scale Q.q sa} {d : Digit s} {F : Profile}
    {V : View Plane E} {n : ℕ} {o : Fin n → E → 𝓞 K}
    (h : Saturation Q J C d F V o) (hC : C ≤ C') :
    Saturation Q J C' d F V o := by
  unfold Saturation at *
  have := d.R_pos
  exact le_trans (by gcongr) h

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/DigitCircuit.lean -/
section

/- # Full digit circuits and digit theorem specification

Similarly to the finite comparison (`Admissible`, `UnboundedGain`),
this is quantified with an explicit constant `C` (the same symbol
for a polynomial degree and for a constant in an estimate, for
simplicity). Also see variations noted in the low and test definitions.

This interface asks for a full circuit for any sufficiently large
lane count (allowed to depend on everything including data which can
vary with scale). This way we will be able to choose the same count
simultaneously for the finite family of circuits in assembly. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Primes NumberField

variable {K : Type} [Field K] [NumberField K]
variable {sa : ScaleParams}

/- Predicate on a view `V`, low signals `lows`, and observable and
tagged signals `o`, `z`. Corresponds to a:full. -/
structure FullDigit (Q : DigitPrime K) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (C : ℕ) {s : Scale Q.q sa} (d : Digit s) (F : Profile)
    {E : Type} [Finite E] (V : View Plane E)
    {ι : Type} [Fintype ι] (lows : ι → Low Q E) {n : ℕ} (o z : Fin n → E → 𝓞 K) : Prop where
  low : LowOK V n lows ((s.m : ℝ) * (s.b : ℝ) ^ 10) ((s.m : ℝ) ^ C)
  height (i : Fin n) (e : E) :
    WidthLE (z i e) (d.j * Q.c + (if d.low then (s.m : ℝ) else 1) * Real.log d.R ^ C)
  tag {k : Type} [Field k] {A : SpectralAlgebra k s.m}
      (t : TagTest Q s A E) (good : t.Good V lows)
      (i : Fin n) (P : Plane) (hP : P ∈ aperturePlus) (hs : P 0 = 1) :
    A.Pass s.m (t.eval (z i)) (Momentum.of P)
  birth :
    H.center V + charge lows ≤ J.center (V.withLows lows) + n * (C / d.R)
  peel (i : Fin n) :
    (V.withLows lows).Knows Q.q (fun e => Q.red s.N (z i e - Q.β d.j * o i e)) F
  standalone : Saturation Q J C d F (V.withLows lows) o

/- Existence of full digit circuits for each digit and profile meeting
the aperture constraints, with uniform estimates. -/
def HasDigitCircuits (Q : DigitPrime K) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) : Prop :=
  ∃ C : ℕ, ∀ᶠ s in Scale.large Q.q sa,
    ∀ (d : Digit s) (F : Profile), ApertureProfile F →
      ∀ᶠ n in Filter.atTop,
        ∃ (E : Type) (_ : Finite E) (_ : Nonempty E)
          (ι : Type) (_ : Fintype ι)
          (V : View Plane E) (lows : ι → Low Q E) (o z : Fin n → E → 𝓞 K),
          FullDigit Q H J C d F V lows o z

lemma FullDigit.mono {Q : DigitPrime K} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
    {C C' : ℕ} {s : Scale Q.q sa} {d : Digit s} {F : Profile}
    {E : Type} [Finite E] {V : View Plane E}
    {ι : Type} [Fintype ι] {lows : ι → Low Q E} {n : ℕ} {o z : Fin n → E → 𝓞 K}
    (h : FullDigit Q H J C d F V lows o z) (hC : C ≤ C') :
    FullDigit Q H J C' d F V lows o z where
  low := h.low.mono le_rfl (pow_le_pow_right₀ (by exact_mod_cast s.m_pos) hC)
  height i e σ := (h.height i e σ).trans (by
    have := d.one_le_log_R
    split <;> gcongr)
  tag := h.tag
  birth := h.birth.trans (by have := d.R_pos; gcongr)
  peel := h.peel
  standalone := h.standalone.mono hC

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/Frame.lean -/
section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open MeasureTheory

/- Sites. (Copies at zero implicit.) -/
structure ReadFrame where
  /- Where the output is held. -/
  anchors : Finset Plane
  /- Where shares are held. -/
  shares : Fin 3 → Finset Plane

namespace ReadFrame

variable (r : ReadFrame)

/- Cell for output. -/
def cell : Cell := Cell.hull r.anchors

/- Read profile. -/
def F : Profile := Profile.mask r.shares

/- Specification of the geometry. -/
structure Good : Prop where
  aperture_profile : ApertureProfile r.F
  width : r.cell.width + apertureMass / 100 ≤ (r.cell ⊔ Cell.seg finalSite).width
  integral : apertureMass ≤
    (r.F ⊔ Profile.span r.anchors).mass - (Profile.span r.anchors).mass
  /- If anchors don't already give the tags on the output, then we
  are in the sector where the digit theorem supplies tags, and the
  shares are placed to give tags too. -/
  placement (P : Momentum) (hs : P.s = 1) :
    (∃ u ∈ r.anchors, ((3 / 4 : ℝ) : EReal) < P.coord u) ∨
    (∃ x ∈ aperturePlus, P = .of x ∧ x 0 = 1 ∧
      ∀ i, ∃ u ∈ r.shares i, ((3 / 4 : ℝ) : EReal) < P.coord u)

end ReadFrame
end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/ApertureMass.lean -/
section

/- # Bounds on the aperture mass

Rather than computing the numerical value, we use positivity of angular
measure on the interior, which contains a point on the unit circle. -/

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open MeasureTheory

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

lemma measurableSet_aperture : MeasurableSet aperture := by
  unfold aperture
  simp only [Set.ofPred_and]
  refine (measurableSet_lt ?_ ?_).inter
    ((measurableSet_le ?_ ?_).inter (measurableSet_le ?_ ?_)) <;> fun_prop

lemma apertureMass_pos : 0 < apertureMass := by
  have hc : Integrable (fun P : Plane => P 0) angular :=
    Continuous.integrable_angular (by fun_prop)
  unfold apertureMass
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hc.integrableOn]
  · let s := {P : Plane | 0 < P 0 ∧ 2 * P 0 < P 1 ∧ P 1 < 3 * P 0}
    have ho : IsOpen s := by
      simp only [s, Set.ofPred_and]
      refine (isOpen_lt ?_ ?_).inter ((isOpen_lt ?_ ?_).inter (isOpen_lt ?_ ?_)) <;> fun_prop
    let P : Plane := !₂[5 / 13, 12 / 13]
    have hP : P ∈ s := by norm_num [P, s]
    have hn : ‖P‖ = 1 := by
      have : ‖P‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        norm_num [P]
      nlinarith [norm_nonneg P]
    refine (angular_pos ho hP hn).trans_le (measure_mono ?_)
    exact fun _ h => ⟨h.1.ne', h.1, h.2.1.le, h.2.2.le⟩
  · filter_upwards [ae_restrict_mem measurableSet_aperture] with P hP
    exact hP.1.le

/- A convenient lower bound from restricting to the aperture. -/
lemma mul_apertureMass_le (c : ℝ) {f : Plane → ℝ} (hf : Integrable f angular)
    (hn : ∀ P, 0 ≤ f P) (h : ∀ P ∈ aperture, c * P 0 ≤ f P) :
    c * apertureMass ≤ ∫ P, f P ∂angular := by
  have hc : Integrable (fun P : Plane => c * P 0) angular :=
    Continuous.integrable_angular (by fun_prop)
  rw [apertureMass, ← integral_const_mul]
  exact (setIntegral_mono_on hc.integrableOn hf.integrableOn measurableSet_aperture h).trans
    (setIntegral_le_integral hf (.of_forall hn))

private lemma horizontal_mass : ∫ x : Plane, max (x 0) 0 ∂angular = 1 := by
  simpa only [axis_inner, norm_axis] using integral_posPart_inner_angular axis

lemma ApertureProfile.integral_le_one {F : Plane → ℝ}
    (h : ApertureProfile F) (hF : Integrable F angular) :
    ∫ P, F P ∂angular ≤ 1 := by
  rw [← horizontal_mass]
  exact integral_mono hF (Continuous.integrable_angular (by fun_prop)) h.le

lemma apertureMass_le_one : apertureMass ≤ 1 := by
  calc
    apertureMass = 1 * apertureMass := (one_mul _).symm
    _ ≤ ∫ x : Plane, max (x 0) 0 ∂angular := by
      apply mul_apertureMass_le
      · exact Continuous.integrable_angular (by fun_prop)
      · exact fun _ => le_max_right ..
      · simp
    _ = 1 := horizontal_mass

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/FrameExistence.lean -/
section

/- # Sharing geometry with small mass outside the aperture

As in (a:chosenprofile), two anchors cut out the aperture and their
reflections about the axis site, together with that site itself, give
the three shares. We get the small mass by dominated convergence,
choosing anchors sufficiently far out (there is no size requirement
on the sites). -/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open MeasureTheory Filter
open scoped RealInnerProductSpace Classical Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ReadFrame

variable (L : ℝ) (x : Plane)

private def a : Plane := L • !₂[2, -1]
private def b : Plane := L • !₂[-3, 1]

private def tip : Fin 3 → Plane :=
  ![axis, (2 : ℝ) • axis - a L, (2 : ℝ) • axis - b L]

private def frame : ReadFrame where
  anchors := {a L, b L}
  shares i := {tip L i}

private lemma dot_a : ⟪a L, x⟫ = L * (2 * x 0 - x 1) := by
  rw [a, real_inner_smul_left, plane_inner]
  simp [sub_eq_add_neg]

private lemma dot_b : ⟪b L, x⟫ = L * (x 1 - 3 * x 0) := by
  rw [b, real_inner_smul_left, plane_inner]
  simp [sub_eq_add_neg, add_comm]

private lemma profile :
    (frame L).F x = min (max (x 0) 0)
      (min (max (2 * x 0 - ⟪a L, x⟫) 0) (max (2 * x 0 - ⟪b L, x⟫) 0)) := by
  apply eq_of_forall_le_iff
  intro t
  simp [F, Profile.le_mask_apply, Profile.span, Cell.profile_apply, frame, tip,
    Fin.forall_fin_succ, inner_sub_left, real_inner_smul_left]

private lemma profile_le : (frame L).F x ≤ max (x 0) 0 := by
  rw [profile]
  exact min_le_left ..

private lemma profile_pos :
    0 < (frame L).F x ↔ 0 < x 0 ∧ ⟪a L, x⟫ < 2 * x 0 ∧ ⟪b L, x⟫ < 2 * x 0 := by
  simp [profile]

variable {L x}

/- If both anchor pairings are below twice the horizontal coordinate,
we're in the wider sector. -/
private lemma in_plus (hL : 20 ≤ L) (hx : 0 < x 0)
    (ha : ⟪a L, x⟫ < 2 * x 0) (hb : ⟪b L, x⟫ < 2 * x 0) :
    x ∈ aperturePlus := by
  rw [dot_a] at ha
  rw [dot_b] at hb
  have h : 0 < L := by linarith
  have hLx := mul_le_mul_of_nonneg_right hL hx.le
  refine ⟨hx, (mul_le_mul_iff_right₀ h).mp ?_, (mul_le_mul_iff_right₀ h).mp ?_⟩ <;>
    linarith

/- In the narrower sector, the anchors don't pay and the profile reaches full value. -/
private lemma in_aperture (hL : 20 ≤ L) (h : x ∈ aperture) :
    (frame L).cell.support x ≤ 0 ∧ (frame L).F x = x 0 := by
  have hL' : 0 ≤ L := by linarith
  have ha : ⟪a L, x⟫ ≤ 0 := by
    rw [dot_a]
    exact mul_nonpos_of_nonneg_of_nonpos hL' (sub_nonpos.mpr h.2.1)
  have hb : ⟪b L, x⟫ ≤ 0 := by
    rw [dot_b]
    exact mul_nonpos_of_nonneg_of_nonpos hL' (sub_nonpos.mpr h.2.2)
  constructor
  · simp [cell, frame, ha, hb]
  · rw [profile, max_eq_left h.1.le]
    refine min_eq_left (le_min (le_max_of_le_left ?_) (le_max_of_le_left ?_)) <;>
      linarith [h.1]

private lemma frame_profile (hL : 20 ≤ L) : ApertureProfile (frame L).F where
  le := profile_le L
  eqOn h := (in_aperture hL h).2
  outside {x} h := by
    apply le_antisymm _ ((frame L).F.apply_nonneg x)
    by_contra! hp
    obtain ⟨hx, ha, hb⟩ := (profile_pos ..).mp hp
    exact h (in_plus hL hx ha hb)

private lemma eventual_profile (x : Plane) :
    ∀ᶠ L in atTop, (frame L).F x = aperture.indicator (fun x => x 0) x := by
  have h (c : ℝ) : ∀ᶠ L in atTop, L * c < 2 * x 0 → c ≤ 0 := by
    rcases le_or_gt c 0 with hc | hc
    · exact .of_forall (fun _ _ => hc)
    · filter_upwards [eventually_ge_atTop (2 * x 0 / c)] with L hL h
      exact (h.not_ge ((div_le_iff₀ hc).mp hL)).elim
  filter_upwards [eventually_ge_atTop (20 : ℝ), h (2 * x 0 - x 1), h (x 1 - 3 * x 0)]
    with L hL hlo hhi
  by_cases hx : x ∈ aperture
  · rw [Set.indicator_of_mem hx]
    exact (frame_profile hL).eqOn hx
  rw [Set.indicator_of_notMem hx]
  apply le_antisymm _ ((frame L).F.apply_nonneg x)
  by_contra! hp
  rw [profile_pos, dot_a, dot_b] at hp
  exact hx ⟨hp.1, sub_nonpos.mp (hlo hp.2.1), sub_nonpos.mp (hhi hp.2.2)⟩

private lemma tendsto_mass :
    Tendsto (fun L => ∫ x, (frame L).F x ∂angular) atTop (𝓝 apertureMass) := by
  rw [apertureMass, ← integral_indicator measurableSet_aperture]
  apply tendsto_integral_filter_of_dominated_convergence (fun x : Plane => max (x 0) 0)
  · exact .of_forall (fun L => (frame L).F.continuous.aestronglyMeasurable)
  · refine .of_forall (fun L => .of_forall (fun x => ?_))
    rw [Real.norm_of_nonneg ((frame L).F.apply_nonneg x)]
    exact profile_le ..
  · exact Continuous.integrable_angular (by fun_prop)
  · exact .of_forall (fun x => tendsto_const_nhds.congr' (EventuallyEq.symm (eventual_profile x)))

/- If neither anchor pays at a target momentum, the momentum must
be finite. Indeed the anchors have opposite vertical components. -/
private lemma no_escape {P : Momentum} (hL : 20 ≤ L) (hs : P.s = 1)
    (ha : P.coord (a L) ≤ ((3 / 4 : ℝ) : EReal))
    (hb : P.coord (b L) ≤ ((3 / 4 : ℝ) : EReal)) :
    P ∈ Set.range Momentum.of := by
  -- Rigid approximants satisfy the same inequalities. Thus they stay
  -- in a compact ball, whose image in momentum space is closed.
  suffices P ∈ Momentum.of '' Metric.closedBall 0 5 from Set.image_subset_range _ _ this
  apply ((isCompact_closedBall ..).image Momentum.continuous_of).isClosed.mem_of_tendsto
    P.tendsto_rigid_of
  filter_upwards [
      (Momentum.stableObs_s.eq 1).eventually (P := P) (by rw [hs, EReal.coe_one]),
      ((Momentum.stableObs_coord _).le _).eventually ha,
      ((Momentum.stableObs_coord _).le _).eventually hb]
    with x hx ax bx
  rw [Momentum.of_s, EReal.coe_eq_coe_iff] at hx
  rw [Momentum.of_coord, EReal.coe_le_coe_iff] at ax bx
  refine ⟨x, mem_closedBall_zero_iff.mpr ?_, rfl⟩
  obtain ⟨_, hlo, hhi⟩ :=
    in_plus (x := x) hL (by linarith) (by linarith) (by linarith)
  have : 0 ≤ x 1 := by linarith
  have : x 1 ≤ 4 := by linarith
  nlinarith [plane_norm_sq x]

private lemma frame_good (hL : 20 ≤ L) : (frame L).Good where
  aperture_profile := frame_profile hL
  width := by
    rw [add_comm, ← le_sub_iff_add_le, Cell.width_sup_seg_sub, div_eq_inv_mul]
    apply mul_apertureMass_le
    · exact Continuous.integrable_angular (by fun_prop)
    · exact fun _ => le_max_right ..
    · intro x hx
      apply le_max_of_le_left
      rw [finalSite, real_inner_smul_left, axis_inner, one_div]
      exact (le_sub_self_iff _).mpr (in_aperture hL hx).1
  integral := by
    let g := Profile.span (frame L).anchors
    let f := (frame L).F ⊔ g
    have hf := Continuous.integrable_angular f.continuous
    have hg := Continuous.integrable_angular g.continuous
    change apertureMass ≤ f.mass - g.mass
    rw [Profile.mass, Profile.mass, ← integral_sub hf hg, ← one_mul apertureMass]
    refine mul_apertureMass_le _ (hf.sub hg) (fun _ => sub_nonneg.mpr (le_max_right ..)) ?_
    intro x hx
    rw [one_mul]
    obtain ⟨h, he⟩ := in_aperture hL hx
    have : g x ≤ 0 := h
    exact (he.ge.trans (le_max_left _ (g x))).trans ((le_sub_self_iff _).mpr this)
  placement P hs := by
    refine or_iff_not_imp_left.mpr ?_
    intro h
    push Not at h
    have ha := h (a L) (by simp [frame])
    have hb := h (b L) (by simp [frame])
    obtain ⟨x, rfl⟩ := no_escape hL hs ha hb
    rw [Momentum.of_s, ← EReal.coe_one, EReal.coe_eq_coe_iff] at hs
    rw [Momentum.of_coord, EReal.coe_le_coe_iff] at ha hb
    refine ⟨x, in_plus hL (by linarith) (by linarith) (by linarith), rfl, hs, ?_⟩
    intro i
    refine ⟨tip L i, Finset.mem_singleton_self _, ?_⟩
    rw [Momentum.of_coord, EReal.coe_lt_coe_iff]
    fin_cases i <;> simp [tip, inner_sub_left, real_inner_smul_left] <;> linarith

/- Sharing geometry with profile mass close to that on the aperture. -/
theorem exists_good {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ReadFrame, r.Good ∧ r.F.mass ≤ apertureMass + ε := by
  obtain ⟨L, hL, h⟩ := ((eventually_ge_atTop 20).and
    (tendsto_mass.eventually (ge_mem_nhds (lt_add_of_pos_right apertureMass hε)))).exists
  exact ⟨frame L, frame_good hL, h⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.ReadFrame

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/LowBudget.lean -/
section

/- # Low angular budget from pointwise overlap

An upper bound on the non-angular coefficients and a packing bound on the
directions in which each low signal can cost anything give a bound for the sum
of budgets. In particular each individual budget is controlled. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Low

open NumberField OAI.NumberTheory.Transcendence.Tensor MeasureTheory

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {E : Type}

private def integrand (a : Low Q E) (P : Plane) : ℝ :=
  (1 + a.h) / a.s * (max (2 * a.v * P 0 - a.cell.support P) 0 / a.v)

private lemma budget_eq (a : Low Q E) : a.budget = ∫ P, integrand a P ∂angular := by
  rw [budget]
  unfold integrand
  rw [integral_const_mul, integral_div]

private lemma integrand_le (a : Low Q E) (P : Plane) {C : ℝ} (hC : 0 ≤ C)
    (ha : (1 + a.h) / a.s ≤ C) :
    integrand a P ≤ C * (2 * (P 0)⁺) := by
  refine mul_le_mul ha ?_ (div_nonneg (le_max_right ..) a.v_pos.le) hC
  rw [div_le_iff₀ a.v_pos, mul_right_comm _ _ a.v]
  exact max_le
    ((sub_le_self _ (a.cell.support_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_posPart _) (mul_nonneg zero_le_two a.v_pos.le)))
    (mul_nonneg (mul_nonneg zero_le_two a.v_pos.le) (posPart_nonneg _))

private lemma integrand_zero (a : Low Q E) (P : Plane)
    (h : 2 * a.v * ‖P‖ ≤ a.cell.support P) :
    integrand a P = 0 := by
  have hs : P 0 ≤ ‖P‖ := by simpa using real_inner_le_norm axis P
  have hs' := mul_le_mul_of_nonneg_left hs (mul_nonneg zero_le_two a.v_pos.le)
  rw [integrand, max_eq_right (sub_nonpos.mpr <| hs'.trans h), zero_div, mul_zero]

/- Angular budget bound if in each direction at most `n` low signals can cost. -/
lemma sum_budget_le {ι : Type} [Fintype ι] (L : ι → Low Q E)
    {n : ℕ} {C : ℝ}
    (hwall : ∀ P : Plane, ∃ t : Finset ι, t.card ≤ n ∧
      ∀ i ∉ t, 2 * (L i).v * ‖P‖ ≤ (L i).cell.support P)
    (hC : 0 ≤ C)
    (hle : ∀ i, (1 + (L i).h) / (L i).s ≤ C) :
    ∑ i, (L i).budget ≤ n * (C * 2) := by
  have hsum (P : Plane) :
      ∑ i, integrand (L i) P ≤ n * (C * (2 * (P 0)⁺)) := by
    obtain ⟨t, ht, hw⟩ := hwall P
    rw [← Finset.sum_subset (Finset.subset_univ t)
      (fun i _ hi => integrand_zero _ P (hw i hi))]
    refine (Finset.sum_le_card_nsmul _ _ _
      (fun i _ => integrand_le (L i) P hC (hle i))).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht)
      (mul_nonneg hC (mul_nonneg zero_le_two <| posPart_nonneg _))
  have hi (i : ι) : Integrable (integrand (L i)) angular :=
    Continuous.integrable_angular (by unfold integrand; fun_prop)
  simp_rw [budget_eq]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  refine (integral_mono (integrable_finsetSum _ (fun i _ => hi i))
    (Continuous.integrable_angular (by fun_prop)) hsum).trans ?_
  have h : ∫ P : Plane, (P 0)⁺ ∂angular = 1 := by
    simpa [posPart_def] using integral_posPart_inner_angular axis
  rw [integral_const_mul, integral_const_mul, integral_const_mul, h, mul_one]

lemma budget_le (a : Low Q E) :
    a.budget ≤ (1 + a.h) / a.s * 2 := by
  have hc : 0 ≤ (1 + a.h) / a.s :=
    div_nonneg (add_nonneg zero_le_one a.h_nonneg) a.s_pos.le
  simpa using sum_budget_le (n := 1) (fun _ : Unit => a)
    (fun _ => ⟨Finset.univ, by simp⟩) hc (fun _ => le_rfl)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Low

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/Charge.lean -/
section

/- # Low charge via width increase -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Low

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {E : Type}

/- Per low signal the charge is the log alphabet size times
the increase in width, from adjoining the destination. -/
lemma charge_eq (a : Low Q E) :
    a.charge = Real.log Q.q * ((a.cell ⊔ Cell.seg a.dest).width - a.cell.width) := by
  rw [Cell.width_sup_seg_sub]
  simp only [charge, dest, real_inner_smul_left, axis_inner]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Low

end

end
