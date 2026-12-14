import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PressurePL

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Birth/Defs.lean -/
section

/- # Birth errors

We formalize t:birth for use in constructing the clock and pulse.
Contexts with all-classical legs, a finite nonempty label set, and
a full label at the center are packaged as `State`s.

When we extend a context by a fresh-label gadget with small birth error,
we want old comparison arguments to still work after paying this error.
In particular an old read whose price was almost full (saturated)
should still be expensive. This requires the birth-error estimate
to hold *also in the presence of the read*.

Accordingly we define birth error in a way that composes and can be
applied even in the presence of other legs. Extending states along
a morphism with birth error ε means paying, in every pushout, a fixed
nominal price plus an amount in [0, ε]. The pushout notion here is
very concrete: all compatible pairs of labels, inheriting both sets of
legs.

`Can S ε P` describes what we can build on top of state `S` by
a sequence of births with total error at most ε. It is like a
specification in a program logic. For example to split an integer signal
`x`, we may aim for

    Can S ε fun T f y => y + (...) = x ∘ f ∧ ...

asking that, in the end, we get a signal `y` with a certain property
in our final state. Intermediate specifications compose by
`Can.bind`, since they are guaranteed in every later extension. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Birth

open OAI.NumberTheory.Transcendence.Tensor

/- A centered label tensor, as a finite nonempty label space with a
`View`. We always read prices and preservation after centering. -/
structure State where
  /- Labels. -/
  E : Type
  [finite : Finite E]
  [nonempty : Nonempty E]
  /- View (to be centered). -/
  view : View Plane E

instance instStateFinite :
    ∀ (self : State), Finite self.E :=
  @State.finite

instance instStateNonempty :
    ∀ (self : State), Nonempty self.E :=
  @State.nonempty

/- Centered view: the leg(s) at the origin include the full label. -/
noncomputable abbrev State.center (S : State) := S.view.center

/- An extension of states: pulls back constants of the local classical
indices to constants of the new local classical indices. -/
structure Hom (S T : State) where
  /- Projection of labels. -/
  proj : T.E → S.E
  /- Old local information is available. -/
  map : S.center.comap proj ≤ T.center

variable {S T U V : State}

instance : CoeFun (Hom S T) (fun _ => T.E → S.E) := ⟨Hom.proj⟩

/- Identity map. -/
def Hom.id (S : State) : Hom S S :=
  ⟨fun x => x, fun _ _ _ h => h⟩

/- Composition of extensions, in diagram order. -/
def Hom.trans (f : Hom S T) (g : Hom T U) : Hom S U :=
  ⟨f ∘ g, fun _ _ _ h => f.map (g.map h)⟩

/- Free amalgamation/pushout. Requiring the pointwise description
avoids going through categorical universal properties.

```
    S --f--> T
    |        |
    g        h
    ↓        ↓
    U --i--> V
``` -/
structure Square (f : Hom S T) (g : Hom S U) (h : Hom T V) (i : Hom U V) : Prop where
  /- The projections commute. -/
  comm (x : V.E) : f (h x) = g (i x)
  /- All compatible pairs occur. -/
  pair (x : T.E) (y : U.E) (hxy : f x = g y) : ∃ z : V.E, h z = x ∧ i z = y
  /- No extra information is available in `V`. -/
  rel {s : Plane} {x y : V.E} :
    T.center.rel s (h x) (h y) → U.center.rel s (i x) (i y) → V.center.rel s x y

/- Nominal price increment `b`, with birth error at most `ε`:
the bounds on the price increment hold also after any other extension.
For the square in the order above the increment is `price V - price U`. -/
def Nominal (f : Hom S T) (b ε : ℝ) : Prop :=
  ∀ ⦃U V : State⦄ ⦃g : Hom S U⦄ ⦃h : Hom T V⦄ ⦃i : Hom U V⦄, Square f g h i →
    ∀ ⦃K : Type⦄ [Field K] (p : ColdPrice K),
      p.center V.view - p.center U.view ∈ Set.Icc b (b + ε)

/- Extension with birth error at most `ε`. We also require surjectivity,
so that the relevant amalgamations exist (nonempty label sets). -/
structure Born (f : Hom S T) (ε : ℝ) : Prop where
  /- The projection is surjective. -/
  surj : Function.Surjective f
  /- There is a nominal price increment. -/
  nominal : ∃ b : ℝ, Nominal f b ε

/- `Can S ε P`: we can extend, paying birth error at most ε, to get
a signal with property `P` forever (property can use the data of `S`
pulled back to the later world). -/
def Can (S : State) (ε : ℝ) {A : Type} (P : (T : State) → Hom S T → (T.E → A) → Prop) :
    Prop :=
  ∃ (T : State) (f : Hom S T), Born f ε ∧ ∃ x : T.E → A,
    ∀ U (g : Hom T U), P U (f.trans g) (x ∘ g)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Sig.lean -/
section

/- # Vectors and the controller operation

The pulse starts from one vector of independent lane signals and uses a
controlled permutation of the lanes at every multiplication stage.
`scramble` acts on the actual signals; `permEntry` gives its decomposition
into sums and products. After extending scalars (for the symbolic splits in
the tangent argument) it acts as the ring automorphism `scrambleOver`. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

/- Vector with `n` lanes of signals on label set `E`. -/
abbrev Sig (n : ℕ) (E R : Type) := Fin n → E → R

variable {n : ℕ} {E R S : Type}

/- Re-index the vector, at label `e`, by moving each lane index `j` to `π e j`. -/
def scramble (π : E → Equiv.Perm (Fin n)) (x : Sig n E R) : Sig n E R :=
  fun i e ↦ x ((π e).symm i) e

theorem scramble_apply (π : E → Equiv.Perm (Fin n)) (x : Sig n E R)
    (i : Fin n) (e : E) :
    scramble π x i e = x ((π e).symm i) e := rfl

variable [CommRing R] [CommRing S]

/- Pointwise homomorphism of vectors. -/
def sigMap (f : R →+* S) : Sig n E R →+* Sig n E S :=
  (f.compLeft E).compLeft (Fin n)

@[simp]
theorem sigMap_apply (f : R →+* S) (x : Sig n E R) (i : Fin n) (e : E) :
    sigMap f x i e = f (x i e) := rfl

variable (π : E → Equiv.Perm (Fin n))

theorem sigMap_scramble (f : R →+* S) (x : Sig n E R) :
    sigMap f (scramble π x) = scramble π (sigMap f x) := rfl

variable (R) in
/- The controller signal for incidence of output `i` and input `j`. -/
def permEntry (i j : Fin n) : E → R :=
  fun e ↦ if j = (π e).symm i then 1 else 0

theorem scramble_apply_eq_sum (x : Sig n E R) (i : Fin n) :
    scramble π x i = ∑ j, permEntry R π i j * x j := by
  funext e
  simp [scramble, permEntry, ite_mul]

variable (R)

theorem sum_permEntry (i : Fin n) :
    ∑ j, permEntry R π i j = 1 := by
  funext e
  simp [permEntry]

theorem permEntry_inv (i j : Fin n) :
    permEntry R π⁻¹ i j = permEntry R π j i := by
  funext e
  change (if j = π e i then (1 : R) else 0) = if i = (π e).symm j then 1 else 0
  simp only [Equiv.eq_symm_apply]
  simp only [eq_comm]

theorem permEntry_mul (i j l : Fin n) :
    permEntry R π i j * permEntry R π i l =
      if j = l then permEntry R π i j else 0 := by
  funext e
  rw [ite_apply]
  by_cases h : j = (π e).symm i
  · simp [permEntry, h, eq_comm]
  · simp [permEntry, h]

variable {R}
variable (φ : (E → R) →+* S)

private theorem proj_row (x : Fin n → S) (i j : Fin n) :
    φ (permEntry R π i j) * ∑ l, φ (permEntry R π i l) * x l =
      φ (permEntry R π i j) * x j := by
  simp [Finset.mul_sum, ← mul_assoc, ← map_mul, permEntry_mul, apply_ite φ, ite_mul]

private theorem proj_col (x : Fin n → S) (i j : Fin n) :
    φ (permEntry R π⁻¹ i j) * ∑ l, φ (permEntry R π j l) * x l =
      φ (permEntry R π⁻¹ i j) * x i := by
  rw [permEntry_inv]
  exact proj_row π φ x j i

private theorem rows_inv (x : Fin n → S) (i : Fin n) :
    ∑ j, φ (permEntry R π⁻¹ i j) * ∑ l, φ (permEntry R π j l) * x l = x i := by
  simp_rw [proj_col π φ x]
  rw [← Finset.sum_mul, ← map_sum, sum_permEntry, map_one, one_mul]

private theorem rows_mul (x y : Fin n → S) (i : Fin n) :
    ∑ j, φ (permEntry R π i j) * (x j * y j) =
      (∑ j, φ (permEntry R π i j) * x j) * ∑ j, φ (permEntry R π i j) * y j := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_right_comm, proj_row, mul_right_comm, mul_assoc]

/- Extension of the permutation action, still an automorphism, when
`φ` maps the genuine signals to some larger ring. -/
def scrambleOver (φ : (E → R) →+* S) (π : E → Equiv.Perm (Fin n)) :
    (Fin n → S) ≃+* (Fin n → S) where
  toFun x i := ∑ j, φ (permEntry R π i j) * x j
  invFun x i := ∑ j, φ (permEntry R π⁻¹ i j) * x j
  left_inv x := funext (rows_inv π φ x)
  right_inv x := by
    funext i
    simpa only [inv_inv] using rows_inv π⁻¹ φ x i
  map_add' x y := by funext i; simp [mul_add, Finset.sum_add_distrib]
  map_mul' x y := funext (rows_mul π φ x y)

theorem scrambleOver_apply (x : Fin n → S) (i : Fin n) :
    scrambleOver φ π x i = ∑ j, φ (permEntry R π i j) * x j := by rfl

theorem scrambleOver_inv :
    scrambleOver φ π⁻¹ = (scrambleOver φ π).symm :=
  RingEquiv.ext fun _ ↦ rfl

/- Controller action is compatible with `φ`, applied pointwise. -/
theorem map_scramble (x : Sig n E R) :
    φ.compLeft (Fin n) (scramble π x) =
      scrambleOver φ π (φ.compLeft (Fin n) x) := by
  funext i
  simp [scrambleOver_apply, scramble_apply_eq_sum]

/- Lead component of a paired pulse vector. -/
def lead : Sig n E (R × R) →+* Sig n E R :=
  sigMap (RingHom.fst R R)

/- Full component of a paired pulse vector. -/
def full : Sig n E (R × R) →+* Sig n E R :=
  sigMap (RingHom.snd R R)

@[simp]
theorem lead_apply (x : Sig n E (R × R)) (i : Fin n) (e : E) :
    lead x i e = (x i e).1 := rfl

@[simp]
theorem full_apply (x : Sig n E (R × R)) (i : Fin n) (e : E) :
    full x i e = (x i e).2 := rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Seed/Sector.lean -/
section

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor

/- A non-degenerate slope interval. -/
structure ClockSector where
  lo : ℝ
  hi : ℝ
  sep : lo < hi

namespace ClockSector

/- Open sector in the right half-plane. -/
def interior (I : ClockSector) (P : Plane) : Prop :=
  0 < P 0 ∧ P 1 / P 0 ∈ Set.Ioo I.lo I.hi

/- Magnitude bound on both endpoints. -/
def MBound (I : ClockSector) (M : ℝ) : Prop :=
  -M ≤ I.lo ∧ I.hi ≤ M

end ClockSector

/- Geometry of one packet: only the endpoint bounds on the ratios relative
to `Ix.hi`, `Iy.lo` are recorded. `q` is the fixed prime (cast), `M` a common
large positive scale for all packets. -/
structure ClockTriple (q M : ℝ) (Ix Iy Iw : ClockSector) : Prop where
  Mx : Ix.MBound M
  My : Iy.MBound M
  Mw : Iw.MBound M
  mg : 1 / M ≤ Iy.lo - Ix.hi
  nx : Ix.hi - Ix.lo ≤ (Iy.lo - Ix.hi) / q^2
  ny : Iy.hi - Iy.lo ≤ (Iy.lo - Ix.hi) / q^2
  fw : ∀ a ∈ Set.Icc Iw.lo Iw.hi,
    (a - Ix.hi) / (Iy.lo - Ix.hi) ∈ Set.Icc (1 - 2 / q) (1 - 1 / (2 * q))

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Params.lean -/
section

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

/- Parameters and basic numerical hypotheses common to low and high pulses. -/
structure Params (q : ℕ) where
  /- Target degree: the multiplicity at low positions and `q` at high positions. -/
  k : ℕ
  /- Large parameter controlling walls, mesh size, errors. -/
  B : ℝ
  q_ge : 2 ≤ q
  k_ge : 2 ≤ k
  k_pow : ∃ a : ℕ, k = q ^ a
  k_le : (k : ℝ) ≤ B
  q_bound : 100 * (q : ℝ) ≤ B
  B_ge : 10 ^ 4 ≤ B

namespace Params

variable {q : ℕ} (p : Params q)

theorem B_pos : 0 < p.B := lt_of_lt_of_le (by positivity) p.B_ge

theorem k_pos : 0 < p.k := lt_of_lt_of_le (by decide) p.k_ge

theorem q_le : (q : ℝ) ≤ p.B := by
  linarith [p.q_bound, show 0 ≤ (q : ℝ) by positivity]

/- Tolerance in horizontal fraction test. -/
def chi : ℝ := (p.B ^ 12)⁻¹

/- Mirror slope cutoff T₀. -/
def T : ℝ := p.B ^ 120

/- Slope cutoff for regular bins. -/
def U : ℝ := p.B ^ 130

/- Slope gap. -/
def g : ℝ := (p.B ^ 200)⁻¹

/- Upper bound on slope mesh. -/
def wf : ℝ := (p.B ^ 250)⁻¹

/- Support bound outside sector W₀. -/
def W : ℝ := p.B ^ 5000

/- Collar width and curvature. -/
def eta : ℝ := (p.B ^ 2)⁻¹

/- Probe scale. -/
def c : ℝ := (p.B ^ 60)⁻¹

/- Relative increase in probe scale. -/
def sigma : ℝ := (p.B ^ 45)⁻¹

/- Depth precision in units of probe scale. -/
def zeta : ℝ := (p.B ^ 40)⁻¹

/- Tangent window width. -/
def w0 : ℝ := (p.B ^ 15)⁻¹

/- Tilt coefficient. -/
def kappa : ℝ := p.sigma / p.T

theorem chi_pos : 0 < p.chi := inv_pos.mpr (pow_pos p.B_pos _)

set_option maxRecDepth 10000 in
theorem T_pos : 0 < p.T := pow_pos p.B_pos _

set_option maxRecDepth 10000 in
theorem U_pos : 0 < p.U := pow_pos p.B_pos _

set_option maxRecDepth 10000 in
theorem g_pos : 0 < p.g := inv_pos.mpr (pow_pos p.B_pos _)

set_option maxRecDepth 10000 in
theorem wf_pos : 0 < p.wf := inv_pos.mpr (pow_pos p.B_pos _)

set_option maxRecDepth 80000 in
theorem W_pos : 0 < p.W := pow_pos p.B_pos _

theorem eta_pos : 0 < p.eta := inv_pos.mpr (pow_pos p.B_pos _)

theorem c_pos : 0 < p.c := inv_pos.mpr (pow_pos p.B_pos _)

theorem sigma_pos : 0 < p.sigma := inv_pos.mpr (pow_pos p.B_pos _)

theorem zeta_pos : 0 < p.zeta := inv_pos.mpr (pow_pos p.B_pos _)

theorem w0_pos : 0 < p.w0 := inv_pos.mpr (pow_pos p.B_pos _)

set_option maxRecDepth 10000 in
theorem kappa_pos : 0 < p.kappa := div_pos p.sigma_pos p.T_pos

end Params
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Tangent/Defs.lean -/
section

/- # Tangent line interface

For Lemma t:transfer (depth transfer), the relevant curvature hypothesis on
the conditioning profile is the availability of supporting lines with
a quantitative gap outside a narrow window. We call such lines tangents.
Only finitely many are needed. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

variable {q : ℕ}

/- A tangent to the conditioning profile; `t0` is the window center.
The line need not make exact contact at the center. -/
structure Tangent (p : Params q) (ψ : ℝ → ℝ) where
  A : ℝ
  C : ℝ
  t0 : ℝ
  t0_mem : t0 ∈ Set.Icc (1 + p.eta) (q - p.eta)
  A_mem : A ∈ Set.Icc 0 1
  C_nonpos : C ≤ 0
  support : ∀ t ∈ Set.Icc 1 (q : ℝ), A * t + C ≤ ψ t
  gap : ∀ t ∈ Set.Icc 1 (q : ℝ), p.w0 ≤ |t - t0| → A * t + C + p.zeta ≤ ψ t

/- The profile is bounded by `q` on the band; the contact sets of finitely
many tangents cover its trimmed band. -/
def TangentCover (p : Params q) (ψ : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 1 (q : ℝ), ψ t ≤ q) ∧
    ∃ S : Finset (Tangent p ψ),
      ∀ t ∈ Set.Icc (1 + 2 * p.eta) (q - 2 * p.eta), ∃ l ∈ S, l.A * t + l.C = ψ t

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Tangent/Psi.lean -/
section

/- # A curved PL profile

We approximate the quadratic `(1 - 3 q η)t + η t²` on `[1,q]` using a finite
maximum of its tangents, as a variant of chord interpolation in t:sat.
This gives the same curvature gap (tangent-line version of t:chordgap). -/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

variable {q : ℕ} (p : Params q)

-- A fine sampling mesh; no need for explicit spacing.
private theorem exists_samples : ∃ s : Finset ℝ,
    (∀ a ∈ s, a ∈ Set.Icc 1 (q : ℝ)) ∧
    (∀ t ∈ Set.Icc 1 (q : ℝ), ∃ a ∈ s, |t - a| < p.w0 / 2) := by
  obtain ⟨s, hs, hfin, hcov⟩ :=
    (isCompact_Icc (a := (1 : ℝ)) (b := (q : ℝ))).finite_cover_balls
      (half_pos p.w0_pos)
  refine ⟨hfin.toFinset, fun a ha => hs (hfin.mem_toFinset.mp ha), fun t ht => ?_⟩
  obtain ⟨a, ha, hd⟩ := Set.mem_iUnion₂.mp (hcov ht)
  exact ⟨a, hfin.mem_toFinset.mpr ha, (Real.dist_eq t a) ▸ Metric.mem_ball.mp hd⟩

private def samples : Finset ℝ := p.exists_samples.choose

private theorem samples_sub {a : ℝ} (ha : a ∈ p.samples) : a ∈ Set.Icc 1 (q : ℝ) :=
  p.exists_samples.choose_spec.1 a ha

private theorem samples_cover {t : ℝ} (ht : t ∈ Set.Icc 1 (q : ℝ)) :
    ∃ a ∈ p.samples, |t - a| < p.w0 / 2 := p.exists_samples.choose_spec.2 t ht

private theorem samples_nonempty : p.samples.Nonempty := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast le_trans (by decide) p.q_ge
  obtain ⟨a, ha, -⟩ := p.samples_cover ⟨le_rfl, hq⟩
  exact ⟨a, ha⟩

private def slopeAt (a : ℝ) := 1 - 3 * q * p.eta + 2 * p.eta * a

private def intercept (a : ℝ) := -(p.eta * a ^ 2)

private def line (a t : ℝ) := p.slopeAt a * t + p.intercept a

/- Convex depth-conditioning profile (finite maximum of tangents). -/
def psi (t : ℝ) := p.samples.sup' p.samples_nonempty (fun a => p.line a t)

/- Representation used to lift `psi` to PL functions. -/
theorem psi_isMax :
    ∃ (s : Finset ℝ) (h : s.Nonempty) (a b : ℝ → ℝ),
      ∀ t, p.psi t = s.sup' h (fun i => a i * t + b i) :=
  ⟨p.samples, p.samples_nonempty, p.slopeAt, p.intercept, fun _ => rfl⟩

private theorem line_le {a : ℝ} (ha : a ∈ p.samples) (t : ℝ) : p.line a t ≤ p.psi t :=
  Finset.le_sup' (fun a => p.line a t) ha

private theorem active (t : ℝ) : ∃ a ∈ p.samples, p.psi t = p.line a t :=
  Finset.exists_mem_eq_sup' p.samples_nonempty (fun a => p.line a t)

private theorem line_formula (a t : ℝ) :
    p.line a t = (1 - 3 * q * p.eta) * t + p.eta * (t ^ 2 - (t - a) ^ 2) := by
  unfold line slopeAt intercept
  ring

private theorem slope_base_nonneg : 0 ≤ 1 - 3 * q * p.eta := by
  apply sub_nonneg.mpr
  have hB := p.B_pos
  unfold eta
  field_simp
  nlinarith [p.B_ge, p.q_bound]

private theorem w0_small : p.w0 ≤ p.eta ∧ p.w0 ≤ 1 := by
  have hB : 1 ≤ p.B := le_trans (by norm_num) p.B_ge
  exact ⟨inv_anti₀ (by positivity)
      (pow_le_pow_right₀ hB (by decide)),
    inv_le_one_of_one_le₀ (one_le_pow₀ hB)⟩

private theorem slope_mem {a : ℝ} (ha : a ∈ p.samples) :
    p.slopeAt a ∈ Set.Icc 0 1 := by
  obtain ⟨ha0, haq⟩ := p.samples_sub ha
  unfold slopeAt
  constructor
  · exact add_nonneg p.slope_base_nonneg (by have := p.eta_pos; positivity)
  · have hη := p.eta_pos
    have h : 2 * a ≤ 3 * q := by linarith
    linear_combination p.eta * h

private theorem intercept_nonpos (a : ℝ) : p.intercept a ≤ 0 := by
  have hη := p.eta_pos
  exact neg_nonpos.mpr (by positivity)

theorem psi_upper {t : ℝ} (ht : 0 ≤ t) : p.psi t ≤ t := by
  obtain ⟨a, ha, eq⟩ := p.active t
  rw [eq]
  unfold line
  linear_combination t * (p.slope_mem ha).2 + p.intercept_nonpos a

theorem psi_lower {t : ℝ} (ht : 1 ≤ t) (htq : t ≤ q) :
    (1 - 3 * q * p.eta) * t ≤ p.psi t := by
  obtain ⟨a, ha, hd⟩ := p.samples_cover ⟨ht, htq⟩
  apply le_trans _ (p.line_le ha t)
  rw [p.line_formula]
  apply le_add_of_nonneg_right
  apply mul_nonneg p.eta_pos.le
  apply sub_nonneg.mpr
  exact sq_le_sq.mpr (le_trans (by linarith [p.w0_small.2]) (le_abs_self t))

theorem psi_nonneg {t : ℝ} (ht : 1 ≤ t) (htq : t ≤ q) : 0 ≤ p.psi t :=
  le_trans (mul_nonneg p.slope_base_nonneg (by positivity)) (p.psi_lower ht htq)

theorem psi_convex : ConvexOn ℝ Set.univ p.psi := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ u v hu hv huv
  simp only [smul_eq_mul]
  obtain ⟨a, ha, eq⟩ := p.active (u * x + v * y)
  calc
    _ = _ := eq
    _ = u * p.line a x + v * p.line a y := by
      unfold line
      linear_combination -p.intercept a * huv
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (p.line_le ha _) hu)
      (mul_le_mul_of_nonneg_left (p.line_le ha _) hv)

theorem psi_lipschitz : LipschitzWith 1 p.psi := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have aux (x y : ℝ) : p.psi x - p.psi y ≤ |x - y| := by
    obtain ⟨a, ha, eq⟩ := p.active x
    rw [eq]
    calc
      _ ≤ p.line a x - p.line a y := sub_le_sub_left (p.line_le ha _) _
      _ = p.slopeAt a * (x - y) := by unfold line; ring
      _ ≤ 1 * |x - y| := (mul_le_mul_of_nonneg_left
        (le_abs_self _) (p.slope_mem ha).1).trans
        (mul_le_mul_of_nonneg_right (p.slope_mem ha).2 (abs_nonneg _))
      _ = _ := one_mul _
  exact abs_le.mpr ⟨by linarith [aux y x, abs_sub_comm x y], aux x y⟩

-- Curvature gap. The nearest sample improves the value by more than ζ.
private theorem zeta_budget :
    p.zeta ≤ p.eta * (p.w0 ^ 2 - (p.w0 / 2) ^ 2) := by
  have hB := p.B_pos
  unfold zeta eta w0
  field_simp
  have : (2 : ℝ) ≤ p.B ^ 8 := by
    have h := p.B_ge
    exact le_trans (by linarith : (2 : ℝ) ≤ p.B)
      (le_self_pow₀ (by linarith) (by decide))
  linarith

private theorem gap {t a : ℝ} (ht : t ∈ Set.Icc 1 (q : ℝ)) (hd : p.w0 ≤ |t - a|) :
    p.line a t + p.zeta ≤ p.psi t := by
  obtain ⟨b, hb, hd'⟩ := p.samples_cover ht
  apply le_trans _ (p.line_le hb t)
  rw [line_formula, line_formula]
  have hη := p.eta_pos
  have h₁ := sq_le_sq.mpr (le_trans hd'.le (le_abs_self _))
  have h₂ := sq_le_sq.mpr (le_trans (abs_of_pos p.w0_pos).le hd)
  linear_combination p.zeta_budget + p.eta * h₁ + p.eta * h₂

theorem psi_cover : TangentCover p p.psi := by
  classical
  let s := p.samples.filter (· ∈ Set.Icc (1 + p.eta) (q - p.eta))
  let tan (a : s) : Tangent p p.psi :=
    have ha := (Finset.mem_filter.mp a.property).1
    { A := p.slopeAt a
      C := p.intercept a
      t0 := a
      t0_mem := (Finset.mem_filter.mp a.property).2
      A_mem := p.slope_mem ha
      C_nonpos := p.intercept_nonpos _
      support := fun t _ => p.line_le ha t
      gap := fun _ ht hd => p.gap ht hd }
  refine ⟨fun t ht => le_trans (p.psi_upper (by linarith [ht.1])) ht.2,
    s.attach.image tan, ?_⟩
  rintro t ⟨ht₁, ht₂⟩
  obtain ⟨a, ha, eq⟩ := p.active t
  have hη := p.eta_pos
  have hd : |t - a| < p.w0 := by
    by_contra! h
    have ht : t ∈ Set.Icc 1 (q : ℝ) := ⟨by linarith, by linarith⟩
    linarith [p.gap ht h, p.zeta_pos]
  have has : a ∈ s := by
    obtain ⟨_, _⟩ := abs_lt.mp (hd.trans_le p.w0_small.1)
    exact Finset.mem_filter.mpr ⟨ha, by constructor <;> linarith⟩
  exact ⟨tan ⟨a, has⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), eq.symm⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Tangent/PsiPL.lean -/
section

/- # The conditioning profile is PL -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {q : ℕ} (p : Params q)

lemma psi_isPL {f : Plane → ℝ} (hf : IsPL f) :
    IsPL (fun P => p.psi (f P)) := by
  obtain ⟨s, hs, a, b, eq⟩ := p.psi_isMax
  let F : PL := ⟨f, hf⟩
  let g := s.sup' hs (fun i => a i • F + PL.const (b i))
  convert g.isPL using 1
  ext
  simp [g, eq, F]

/- Postcompose a PL function with the conditioning profile. -/
def psiPL (f : PL) : PL :=
  ⟨fun P => p.psi (f P), p.psi_isPL f.isPL⟩

@[simp] lemma psiPL_apply (f : PL) (P : Plane) :
    p.psiPL f P = p.psi (f P) := rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

end
end

end
