import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Group.Subgroup.Lattice
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorPrice

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Geometry/RigidBase.lean -/
section

/- ## Rigid approximation of linear observations

Consider the extended-real compactification of a finite-dimensional real vector space
obtained by observing some family of linear coordinates. Every point has a **rigid**
approximating net: each coordinate *finite* at the point can be imposed exactly. Indeed
the projection onto the finite-valued coordinates of a given point takes values in a
finite-dimensional space, so we can correct an approximating net into such a net via
a continuous linear section.

This will allow direct transfer of polyhedral predicates (including rules on sums of
momenta) from finite to compactified momentum space. -/

section

open Filter Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.RigidApprox

/- Extended reals approaching `t`; exactly equal to `t` if finite. -/
noncomputable def atValue (t : EReal) : Filter EReal :=
  𝓝 t ⊓ principal {u | t ≠ ⊥ → t ≠ ⊤ → u = t}

theorem atValue_le (t : EReal) : atValue t ≤ 𝓝 t :=
  inf_le_left

theorem eventually_eq (x : ℝ) : ∀ᶠ u in atValue x, u = ↑x := by
  have h : ∀ᶠ u in atValue x, (x : EReal) ≠ ⊥ → (x : EReal) ≠ ⊤ → u = ↑x :=
    (inf_le_right : atValue x ≤ _)
      (mem_principal_self _)
  exact h.mono fun _ hu ↦ hu (EReal.coe_ne_bot _) (EReal.coe_ne_top _)

/- Both comparisons against an ordinary real eventually agree with the limit ones. -/
theorem eventually_cmp (t : EReal) (x : ℝ) :
    ∀ᶠ u in atValue t, (u ≤ ↑x ↔ t ≤ ↑x) ∧ (↑x ≤ u ↔ ↑x ≤ t) := by
  rcases lt_trichotomy t (x : EReal) with h|h|h
  · have h' : ∀ᶠ u in atValue t, u < ↑x :=
      atValue_le t (gt_mem_nhds h)
    exact h'.mono fun _ hu ↦ ⟨iff_of_true hu.le h.le, iff_of_false hu.not_ge h.not_ge⟩
  · subst t
    exact (eventually_eq x).mono fun _ hu ↦ by subst_vars; exact ⟨.rfl, .rfl⟩
  · have h' : ∀ᶠ u in atValue t, ↑x < u :=
      atValue_le t (lt_mem_nhds h)
    exact h'.mono fun _ hu ↦ ⟨iff_of_false hu.not_ge h.not_ge, iff_of_true hu.le h.le⟩

variable {E I α : Type*}

/- Rigid approximation to a tuple `t` of extended-real values of observations. -/
noncomputable def approx (obs : I → E → EReal) (t : I → EReal) : Filter E :=
  ⨅ i, comap (obs i) (atValue (t i))

theorem tendsto_approx {f : α → E} {l : Filter α}
    {obs : I → E → EReal} {t : I → EReal} :
    Tendsto f l (approx obs t) ↔ ∀ i, Tendsto (fun x ↦ obs i (f x)) l (atValue (t i)) := by
  simp only [approx, tendsto_iInf, tendsto_comap_iff]
  rfl

theorem tendsto_obs (obs : I → E → EReal) (t : I → EReal) (i : I) :
    Tendsto (obs i) (approx obs t) (atValue (t i)) :=
  tendsto_approx.mp tendsto_id i

variable [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/- Rigid approximation is possible as soon as topological approximation is. -/
theorem approx_neBot (obs : I → E →ₗ[ℝ] ℝ) {x : α → E} {l : Filter α} [l.NeBot]
    {t : I → EReal} (h : ∀ i, Tendsto (fun j ↦ ↑(obs i (x j))) l (𝓝 (t i))) :
    (approx (fun i x ↦ ↑(obs i x)) t).NeBot := by
  -- Project onto those coordinates finite at t.
  let F := {i // t i ≠ ⊥ ∧ t i ≠ ⊤}
  let y : F → ℝ := fun i ↦ (t i.val).toReal
  have hy (i) : (↑(y i) : EReal) = t i.val := EReal.coe_toReal i.property.2 i.property.1
  let p : E →ₗ[ℝ] F → ℝ := LinearMap.pi fun i ↦ obs i.val
  have hp : Tendsto (fun j ↦ p (x j)) l (𝓝 y) := by
    refine tendsto_pi_nhds.mpr fun i ↦ EReal.tendsto_coe.mp ?_
    rw [hy]
    exact h i.val
  let z : p.range :=
    ⟨y, p.range.closed_of_finiteDimensional.mem_of_tendsto hp
        (.of_forall fun j ↦ ⟨x j, rfl⟩)⟩
  let δ (j : α) := z - p.rangeRestrict (x j)
  have hδ : Tendsto δ l (𝓝 0) := by
    have hp' : Tendsto (fun j ↦ p.rangeRestrict (x j)) l (𝓝 z) :=
      tendsto_subtype_rng.mpr hp
    simpa only [sub_self] using (tendsto_const_nhds (x := z)).sub hp'
  obtain ⟨s, hs⟩ := p.rangeRestrict.exists_rightInverse_of_surjective p.range_rangeRestrict
  -- Correct the approximating net using the linear section.
  refine Tendsto.neBot (f := fun j ↦ x j + s (δ j)) (x := l)
    (tendsto_approx.mpr fun i ↦ tendsto_inf.mpr ⟨?_, tendsto_principal.mpr (.of_forall ?_)⟩)
  · have hc : Tendsto (fun j ↦ (obs i (s (δ j)) : EReal)) l (𝓝 (0 : ℝ)) := by
      apply EReal.tendsto_coe.mpr
      simpa only [map_zero, Function.comp_def, LinearMap.comp_apply] using
        (((obs i).comp s).continuous_of_finiteDimensional.tendsto 0).comp hδ
    have hc' : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2) (t i, (0 : ℝ)) :=
      EReal.continuousAt_add (.inr (EReal.coe_ne_bot 0)) (.inr (EReal.coe_ne_top 0))
    simpa only [Function.comp_def, map_add, EReal.coe_add, EReal.coe_zero, add_zero] using
      hc'.tendsto.comp ((h i).prodMk_nhds hc)
  · intro j hb ht
    have he : p.rangeRestrict (s (δ j)) = δ j :=
      LinearMap.ext_iff.mp hs (δ j)
    have he' : p.rangeRestrict (x j + s (δ j)) = z := by
      rw [map_add, he]
      exact add_sub_cancel _ _
    let k : F := ⟨i, hb, ht⟩
    change ((p.rangeRestrict (x j + s (δ j))).val k : EReal) = t i
    rw [he']
    exact hy k

end OAI.NumberTheory.ExtendedRiemannHypothesis.RigidApprox

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Params.lean -/
section

/- # Parameters for the clock construction

Finite quantitative estimates are collected separately from checking them under asymptotic
hypotheses. `Params` contains the inputs to these estimates. In addition to parameters from
the paper (`q` prime, `m` multiplicity, `M` a bound for Seed geometry) it includes a convenient
slack parameter `B`: this can be taken polylogarithmic in `m`. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

/- Parameters for the finite estimates in the high-digit construction. -/
structure Params where
  q : ℕ
  m : ℕ
  M : ℝ
  /- Slack parameter, also the number of chunks (indexed by `Fin B`). -/
  B : ℕ
  q_lower : 1000000 ≤ q
  B_lower : q ≤ B
  m_lower : B ^ 500 ≤ m
  M_lower : 1000 * (q : ℝ) ≤ M
  m_upper : (m : ℝ) ≤ Real.exp B
  M_upper : M ≤ Real.exp B

namespace Params

variable (p : Params)

/- The order of the Hermite interpolation in the bit identity. -/
def k : ℕ := 4 * p.m * p.B

/- Number of scaled slots. -/
def d : ℕ := 2 * p.m * p.B

/- Lower threshold on slope (displacement per multiplication). -/
def a : ℝ := 1 / (10 * (p.q : ℝ) * p.k)

/- Upper threshold on slope (displacement per multiplication). -/
def b : ℝ := 10 / ((p.q : ℝ) * p.k)

/- Distance to low residue site. -/
def V : ℝ := ((p.m : ℝ) * p.M) ^ 40

/- Wall height. -/
def Z : ℝ := ((p.m : ℝ) * p.M) ^ 60

/- Depth chosen for `γ`, which generates the `r`-th power of the prime over `q`. -/
def r : ℕ := p.B ^ 400

/- Birth tolerance assigned to one job. -/
def tol : ℝ := Real.exp (-((p.B : ℝ) ^ 40))

/- Shorthand for collecting the lower bounds. -/
theorem lower :
    1000000 ≤ p.q ∧ p.q ≤ p.B ∧ p.B ^ 500 ≤ p.m ∧ 1000 * (p.q : ℝ) ≤ p.M :=
  ⟨p.q_lower, p.B_lower, p.m_lower, p.M_lower⟩

/- Shorthand for collecting the bounds. -/
theorem bounds :
    (1000000 ≤ p.q ∧ p.q ≤ p.B ∧ p.B ^ 500 ≤ p.m ∧ 1000 * (p.q : ℝ) ≤ p.M) ∧
    ((p.m : ℝ) ≤ Real.exp p.B ∧ p.M ≤ Real.exp p.B) :=
  ⟨p.lower, p.m_upper, p.M_upper⟩

end Params

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Window/API.lean -/
section

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

/- The alphabet used by one job. `B` indexes the number of chunks. -/
inductive Letter (B : ℕ)
  | bit
  | low (j : Fin B)
  | pad (j : Fin B)
  deriving DecidableEq

namespace Letter

variable {B : ℕ}

/- Degree contributed to the denominator. -/
@[simp]
def scaled : Letter B → ℕ
  | bit => 0
  | low _ | pad _ => 1

/- Degree contributed to the numerator width bound. -/
@[simp]
def cost : Letter B → ℕ
  | bit | pad _ => 0
  | low _ => 1

/- Whether this letter is one of the pads. -/
def isPad (x : Letter B) : Prop :=
  ∃ j, x = pad j

/- The alphabet is an optional choice of one of the two non-bit letter types with chunk. -/
def equiv (B : ℕ) : Letter B ≃ Option (Fin B ⊕ Fin B) where
  toFun
    | bit => none
    | low j => some (.inl j)
    | pad j => some (.inr j)
  invFun
    | none => bit
    | some (.inl j) => low j
    | some (.inr j) => pad j
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | (_ | _)) <;> rfl

instance : Fintype (Letter B) := Fintype.ofEquiv _ (equiv B).symm

@[simp]
theorem card (B : ℕ) : Fintype.card (Letter B) = 2 * B + 1 := by
  simp [Fintype.card_congr (equiv B), two_mul]

end Letter

noncomputable section

variable {C R : Type*} [Ring R] {B : ℕ}

open Classical in
/- Keep just the selected blocks (row = destination cell, column = source cell). -/
def mask (p : C → C → Prop) : Matrix C C R →+ Matrix C C R where
  toFun M := Matrix.of fun i j => if p i j then M i j else 0
  map_zero' := by ext; simp
  map_add' := by intro M N; ext; simp; split <;> simp

open Classical in
theorem mask_apply (p : C → C → Prop) (M : Matrix C C R) (i j : C) :
    mask p M i j = if p i j then M i j else 0 :=
  rfl

variable [Fintype C] [DecidableEq C]

/- Subgroups of matrices graded by two natural numbers, amounting to an abstract path
calculus. They replace having to use concrete sequences of blocks as paths. Think of
`grade d c` as matrices of path degree ≤ d with at least c credits (tags). -/
structure Pot (C R : Type*) [Ring R] [Fintype C] [DecidableEq C] where
  grade : ℕ → ℕ → AddSubgroup (Matrix C C R)
  mono {d e c g : ℕ} : d ≤ e → g ≤ c → grade d c ≤ grade e g
  one_mem : 1 ∈ grade 0 0
  mul_mem {d e c g : ℕ} {x y : Matrix C C R} :
    x ∈ grade d c → y ∈ grade e g → x * y ∈ grade (d + e) (c + g)
  mask_mem {d c : ℕ} (p : C → C → Prop) {x : Matrix C C R} :
    x ∈ grade d c → mask p x ∈ grade d c

/- Input assumptions on letter matrices for the tag calculation.

One chunk's low letter is split into two side pieces and a middle piece. Middle has positive
credit; a side piece has full credit `m` after masking to keep just the blocks that don't
move to the expected side. The set `pool` serves only to witness pairwise commutation. -/
structure WindowTest (t : C → ℝ) (a b : ℝ) (m : ℕ) (T : Letter B → Matrix C C R)
    (p : Pot C R) where
  chunk : Fin B
  lo : Matrix C C R
  mid : Matrix C C R
  hi : Matrix C C R
  pool : Set (Matrix C C R)
  commute {x y} : x ∈ pool → y ∈ pool → Commute x y
  letter_pool x : T x ∈ pool
  lo_pool : lo ∈ pool
  mid_pool : mid ∈ pool
  hi_pool : hi ∈ pool
  idem : T .bit * T .bit = T .bit
  low_sub_pad j : T (.low j) - T (.pad j) = T .bit
  split : lo + mid + hi = T (.low chunk)
  letter_mem x : T x ∈ p.grade 1 0
  lo_mem : lo ∈ p.grade 1 0
  mid_mem : mid ∈ p.grade 1 1
  hi_mem : hi ∈ p.grade 1 0
  lo_mask_mem : mask (fun i j => a ≤ t i - t j) lo ∈ p.grade 1 m
  hi_mask_mem : mask (fun i j => t i - t j < b) hi ∈ p.grade 1 m

/- In each window test, the difference between the bit and the correction is a tagged part
(full credit `m`) plus a slow part (all nonzero blocks have small displacement), both of
bounded degree. Here `[a,b)` is the single window used. -/
def Criterion (t : C → ℝ) (a b : ℝ) (m k : ℕ) (T : Letter B → Matrix C C R)
    (corr : Matrix C C R) : Prop :=
  ∀ (p : Pot C R), WindowTest t a b m T p →
    ∃ x ∈ p.grade (2*k) m, ∃ y ∈ p.grade (2*k) 0,
      T .bit - corr = x + y ∧ ∀ i j : C, y i j ≠ 0 → t i - t j < 2 * k * a

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Formula/Expr.lean -/
section

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

/- A formula for computing on vectors indexed by cells `C`,
using letters from `L`. -/
inductive Expr (C L : Type)
  /- Keep selected cells, zero the rest, multiply by `z`. -/
  | diag (z : ℤ) (keep : C → Bool)
  /- Apply just the row `i`, column `j` block of letter `l`. -/
  | block (i j : C) (l : L)
  | add (f g : Expr C L)
  | mul (f g : Expr C L)

namespace Expr

variable {C L : Type}

/- Evaluation in matrices. -/
def eval {R : Type*} [Ring R] [Fintype C] [DecidableEq C]
    (T : L → Matrix C C R) : Expr C L → Matrix C C R
  | diag z keep => Matrix.diagonal fun i => if keep i then z else 0
  | block i j l => Matrix.single i j (T l i j)
  | add f g => f.eval T + g.eval T
  | mul f g => f.eval T * g.eval T

/- Number of (letter) leaves in the formula. In computation with signals, this
is the number of fan splits to charge for (excluding any initial split). -/
def leaves : Expr C L → ℕ
  | diag .. => 0
  | block .. => 1
  | add f g => f.leaves + g.leaves
  | mul f g => f.leaves + g.leaves

/- Mass for propagating widths: additive at sums, multiplicative at products,
and always at least `1`. The latter condition is important because in signal
computations a fan split with input zero can still have output
blocks carrying nonzero signals. -/
def mass : Expr C L → ℕ
  | diag z _ => max 1 z.natAbs
  | block .. => 1
  | add f g => f.mass + g.mass
  | mul f g => f.mass * g.mass

theorem mass_pos (f : Expr C L) : 0 < f.mass := by
  induction f with
  | diag z _ => exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 z.natAbs)
  | block => exact Nat.zero_lt_one
  | add _ _ hf hg => exact Nat.add_pos_left hf _
  | mul _ _ hf hg => exact Nat.mul_pos hf hg

/- Maximum degree along any path (including paths with zero coefficients). -/
def deg (w : L → ℕ) : Expr C L → ℕ
  | diag .. => 0
  | block _ _ l => w l
  | add f g => max (f.deg w) (g.deg w)
  | mul f g => f.deg w + g.deg w

/- Syntactic witness that every contributing path contains a block satisfying `P`. -/
def Forces (P : C → C → L → Prop) : Expr C L → Prop
  | diag z _ => z = 0
  | block i j l => P i j l
  | add f g => f.Forces P ∧ g.Forces P
  | mul f g => f.Forces P ∨ g.Forces P

/- Syntactic witness of homogeneity for the indicated letter weights.
For instance, `diag 0 keep` has every weighted degree under this definition. -/
def Homogeneous (w : L → ℕ) : Expr C L → ℕ → Prop
  | diag z _, n => z = 0 ∨ n = 0
  | block _ _ l, n => w l = n
  | add f g, n => f.Homogeneous w n ∧ g.Homogeneous w n
  | mul f g, n => ∃ n₁ n₂, n₁ + n₂ = n ∧ f.Homogeneous w n₁ ∧ g.Homogeneous w n₂

/- Simultaneously scaling letters in a homogeneous formula. -/
theorem Homogeneous.eval_scale
    {R k : Type*} [Ring R] [CommSemiring k] [Algebra k R] [Fintype C] [DecidableEq C]
    {w : L → ℕ} {f : Expr C L} {n : ℕ} (h : f.Homogeneous w n)
    (T : L → Matrix C C R) (γ : k) :
    f.eval (fun l => γ ^ w l • T l) = γ ^ n • f.eval T := by
  induction f generalizing n with
  | diag z keep =>
    obtain rfl | rfl := h <;> simp [eval]
  | block i j l =>
    change w l = n at h
    simp [eval, h]
  | add _ _ hf hg =>
    rw [eval, eval, hf h.1, hg h.2, smul_add]
  | mul _ _ hf hg =>
    obtain ⟨_, _, rfl, h₁, h₂⟩ := h
    rw [eval, eval, hf h₁, hg h₂, smul_mul_smul_comm, pow_add]

end Expr

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Formula/API.lean -/
section

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

structure IsCorrection (p : Params) {C : Type} [Fintype C] [DecidableEq C]
    (t : C → ℝ) (f : Expr C (Letter p.B)) : Prop where
  deg : f.deg (fun _ => 1) ≤ 2 * p.k
  cost : f.deg Letter.cost ≤ p.d - p.m
  homogeneous : f.Homogeneous Letter.scaled p.d
  leaves : (f.leaves : ℝ) ≤ Real.exp ((p.B : ℝ) ^ 30)
  mass : (f.mass : ℝ) ≤ Real.exp (p.m * (p.B : ℝ) ^ 30)
  forces : f.Forces (fun i j l => l.isPad ∧ p.a ≤ t i - t j)
  criterion {R : Type} [Ring R] (T : Letter p.B → Matrix C C R) :
    Criterion t p.a p.b p.m p.k T (f.eval T)

/- The correction formula theorem: given the parameters, cells, and any times
in the allowed span, there exists a correction formula. -/
def FormulaThm : Prop :=
  ∀ (p : Params) {C : Type} [Fintype C] [DecidableEq C] (t : C → ℝ),
    (Fintype.card C : ℝ) ≤ Real.exp ((p.B : ℝ) ^ 4) →
    (∀ i j, t i - t j ≤ 4 / p.q) →
    ∃ f, IsCorrection p t f

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Window/Series.lean -/
section

/- # Polarized series

We use (multivariate) Hurwitz series to do ordered factorization of polarized exponentials
in the clock construction. This gives a compact way to handle the combinatorics
of labelled slots and their square-free variables. A coefficient corresponds to
the contribution for ONE choice of slots (not a sum over choices), and is indexed
by the multiset of slot colors. Thus multiplication carries binomial factors.
The ring works integrally, including over noncommutative rings.

For comparison the univariate polynomial variant is used elsewhere
(`OAI/NumberTheory/Transcendence/Deep/Hurwitz`). -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

/- Polarized series in slots colored by `α`, with coefficients in `R`. -/
def Series (α R : Type*) := Multiset α → R

namespace Series

variable {α β R : Type*} [Ring R]

instance : AddCommGroup (Series α R) := inferInstanceAs (AddCommGroup (Multiset α → R))

/- Read the coefficient on slots with the specified multiset of colors. -/
def coeff (s : Multiset α) : Series α R →+ R where
  toFun f := f s
  map_zero' := rfl
  map_add' _ _ := rfl

theorem ext {f g : Series α R} (h : ∀ s, coeff s f = coeff s g) : f = g :=
  funext h

/- Construct a series given coefficients. -/
def ofCoeff (p : Multiset α → R) : Series α R := p

@[simp]
theorem coeff_ofCoeff (p : Multiset α → R) (s : Multiset α) : coeff s (ofCoeff p) = p s :=
  rfl

instance : Mul (Series α R) where
  mul f g := ofCoeff fun s => (s.antidiagonal.map fun p => coeff p.1 f * coeff p.2 g).sum

theorem coeff_mul (s : Multiset α) (f g : Series α R) :
    coeff s (f * g) = (s.antidiagonal.map fun p => coeff p.1 f * coeff p.2 g).sum :=
  rfl

@[simp]
theorem coeff_mul_empty (f g : Series α R) :
    coeff 0 (f * g) = coeff 0 f * coeff 0 g := by
  simp [coeff_mul]

instance : NonUnitalNonAssocRing (Series α R) where
  zero_mul _ := by apply Series.ext; intro s; simp [coeff_mul]
  mul_zero _ := by apply Series.ext; intro s; simp [coeff_mul]
  left_distrib _ _ _ := by apply Series.ext; intro s; simp [coeff_mul, mul_add, Multiset.sum_map_add]
  right_distrib _ _ _ := by apply Series.ext; intro s; simp [coeff_mul, add_mul, Multiset.sum_map_add]

def D (x : α) : Series α R →+ Series α R where
  toFun f := ofCoeff (fun s => coeff (x ::ₘ s) f)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem coeff_D (x : α) (s : Multiset α) (f : Series α R) :
    coeff s (D x f) = coeff (x ::ₘ s) f :=
  rfl

theorem D_mul (x : α) (f g : Series α R) :
    D x (f * g) = D x f * g + f * D x g := by
  apply Series.ext
  intro s
  simp [coeff_mul, coeff_D, add_comm]

open Classical in
/- Series concentrated at the empty multiset. -/
def const : R →+ Series α R where
  toFun r := ofCoeff fun s => if s = 0 then r else 0
  map_zero' := by apply Series.ext; intro s; simp
  map_add' _ _ := by apply Series.ext; intro s; simp; split <;> simp

open Classical in
theorem coeff_const (s : Multiset α) (r : R) :
    coeff s (const r) = if s = 0 then r else 0 :=
  rfl

@[simp]
theorem coeff_const_empty (r : R) :
    coeff (0 : Multiset α) (const r) = r := by
  simp [coeff_const]

@[simp]
theorem D_const (x : α) (r : R) : D x (const r) = 0 := by
  apply Series.ext
  intro s
  simp [coeff_D, coeff_const]

theorem coeff_const_mul (s : Multiset α) (r : R) (f : Series α R) :
    coeff s (const r * f) = r * coeff s f := by
  induction s using Multiset.induction_on generalizing f with
  | empty => simp
  | cons x s ih =>
    rw [← coeff_D, ← coeff_D, D_mul, D_const, zero_mul, zero_add, ih]

theorem coeff_mul_const (s : Multiset α) (f : Series α R) (r : R) :
    coeff s (f * const r) = coeff s f * r := by
  induction s using Multiset.induction_on generalizing f with
  | empty => simp
  | cons x s ih =>
    rw [← coeff_D, ← coeff_D, D_mul, D_const, mul_zero, add_zero, ih]

instance : Ring (Series α R) where
  mul_assoc f g h := by
    apply Series.ext
    intro s
    induction s using Multiset.induction_on generalizing f g h with
    | empty => simp [mul_assoc]
    | cons x s ih =>
      rw [← coeff_D, ← coeff_D]
      simp only [D_mul, add_mul, mul_add, map_add, ih, add_assoc]
  one := const 1
  one_mul f := by apply Series.ext; intro s; exact (coeff_const_mul _ _ _).trans (one_mul _)
  mul_one f := by apply Series.ext; intro s; exact (coeff_mul_const _ _ _).trans (mul_one _)

@[simp]
theorem const_one : const (1 : R) = (1 : Series α R) :=
  rfl

open Classical in
theorem coeff_one (s : Multiset α) :
    coeff s (1 : Series α R) = if s = 0 then 1 else 0 :=
  rfl

@[simp]
theorem coeff_one_empty :
    coeff 0 (1 : Series α R) = 1 :=
  coeff_const_empty _

@[simp]
theorem D_one (x : α) : D x (1 : Series α R) = 0 :=
  D_const _ _

theorem const_mul (x y : R) :
    const (x * y) = (const x : Series α R) * const y := by
  apply Series.ext
  intro s
  rw [coeff_const_mul, coeff_const, coeff_const]
  split <;> simp

/- Pull back the colors along a map. -/
def pull (σ : β → α) : Series α R →+ Series β R where
  toFun f := ofCoeff (fun s => coeff (s.map σ) f)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem coeff_pull (σ : β → α) (s : Multiset β) (f : Series α R) :
    coeff s (pull σ f) = coeff (s.map σ) f :=
  rfl

theorem D_pull (σ : β → α) (x : β) (f : Series α R) :
    D x (pull σ f) = pull σ (D (σ x) f) := by
  apply Series.ext; intro s; simp [coeff_D, coeff_pull]

@[simp]
theorem pull_one (σ : β → α) : pull σ (1 : Series α R) = 1 := by
  apply Series.ext
  intro s
  rw [coeff_pull, coeff_one, coeff_one]
  classical
  exact if_congr Multiset.map_eq_zero rfl rfl

theorem pull_mul (σ : β → α) (f g : Series α R) :
    pull σ (f * g) = pull σ f * pull σ g := by
  apply Series.ext
  intro s
  induction s using Multiset.induction_on generalizing f g with
  | empty => simp [coeff_pull]
  | cons x s ih =>
    rw [← coeff_D, ← coeff_D]
    simp only [D_pull, D_mul, map_add, ih]

/- Polarized exponential. We will apply this to pairwise commuting letters `T`;
otherwise we simply multiply in one order (which can vary arbitrarily by coefficient). -/
def expo (T : α → R) : Series α R :=
  ofCoeff (fun s => (s.toList.map T).prod)

variable {T : α → R}

theorem coeff_expo (s : Multiset α) (T : α → R) :
    coeff s (expo T) = (s.toList.map T).prod :=
  rfl

@[simp]
theorem coeff_expo_empty (T : α → R) : coeff 0 (expo T) = 1 := by
  simp [coeff_expo]

theorem coeff_expo_list (hc : ∀ x y, Commute (T x) (T y)) (l : List α) :
    coeff (l : Multiset α) (expo T) = (l.map T).prod := by
  have h : List.Perm l (l : Multiset α).toList := Multiset.coe_eq_coe.mp (by simp)
  refine ((h.map T).prod_eq' ?_).symm
  rw [List.pairwise_map]
  exact List.pairwise_of_forall hc

theorem coeff_expo_cons (hc : ∀ x y, Commute (T x) (T y)) (x : α) (s : Multiset α) :
    coeff (x ::ₘ s) (expo T) = T x * coeff s (expo T) := by
  simpa only [coeff_expo, ← Multiset.cons_coe, Multiset.coe_toList, List.map_cons,
    List.prod_cons] using coeff_expo_list hc (x :: s.toList)

theorem coeff_expo_cons' (hc : ∀ x y, Commute (T x) (T y)) (x : α) (s : Multiset α) :
    coeff (x ::ₘ s) (expo T) = coeff s (expo T) * T x := by
  have e : ((s.toList ++ [x]) : Multiset α) = x ::ₘ s := by
    rw [← Multiset.coe_add, Multiset.coe_toList, add_comm, Multiset.coe_singleton,
      Multiset.singleton_add]
  rw [← e, coeff_expo_list hc]
  simp [coeff_expo]

theorem D_expo (hc : ∀ x y, Commute (T x) (T y)) (x : α) :
    D x (expo T) = expo T * const (T x) := by
  apply Series.ext; intro s; rw [coeff_D, coeff_mul_const, coeff_expo_cons' hc]

theorem D_expo' (hc : ∀ x y, Commute (T x) (T y)) (x : α) :
    D x (expo T) = const (T x) * expo T := by
  apply Series.ext; intro s; rw [coeff_D, coeff_const_mul, coeff_expo_cons hc]

theorem pull_expo (hc : ∀ x y, Commute (T x) (T y)) (σ : β → α) :
    pull σ (expo T) = expo (T ∘ σ) := by
  apply Series.ext
  intro s
  rw [coeff_pull]
  induction s using Multiset.induction_on with
  | empty => simp
  | cons _ _ ih =>
    rw [Multiset.map_cons, coeff_expo_cons hc, coeff_expo_cons (T := T ∘ σ) (fun _ _ => hc _ _), ih]
    rfl

end Series

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Window/Definitions.lean -/
section

/- # Factorization algorithm and template terms

This file defines:
* The Newton iteration `iterate` computing the two inverse factors at a speed threshold.
* Inverse factors `fast` and `slow` as series (the limits of this iteration).
* The window series at a speed interval and `insertWindow`, the expression for one extra
  slot, with that slot projected to fast blocks (important for peeling).
* Terms `Term` in the clock correction template, evaluated from the above.

We define the algorithm even for noncommuting letters (but the validity statements later
will only be for commuting letters). -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

open Series

variable {C R α : Type*} [Fintype C] [DecidableEq C] [Ring R]

/- Which range of speeds. -/
inductive Side
  | fast
  | slow

/- Displacement `d` in the specified range, with degree `n`. -/
def Side.allows : Side → (u : ℝ) → (n : ℕ) → (d : ℝ) → Prop
  | .fast, u, n, d => n * u ≤ d
  | .slow, u, n, d => d < n * u

/- Keep the blocks on one side of the speed threshold `u`, counting `n` extra slots
(used with `n` zero or one). -/
def cut (side : Side) (t : C → ℝ) (u : ℝ) (n : ℕ) : (Series α (Matrix C C R)) →+ (Series α (Matrix C C R)) where
  toFun f := ofCoeff fun s =>
    mask (fun i j => side.allows u (s.card + n) (t i - t j)) (coeff s f)
  map_zero' := by refine Series.ext fun _ => ?_; simp
  map_add' _ _ := by refine Series.ext fun _ => ?_; simp

theorem coeff_cut (side : Side) (t : C → ℝ) (u : ℝ) (n : ℕ) (f : (Series α (Matrix C C R))) (s : Multiset α) :
    coeff s (cut side t u n f) =
      mask (fun i j => side.allows u (s.card + n) (t i - t j)) (coeff s f) :=
  rfl

variable (t : C → ℝ)

/- Iterates approximating the pair `(fast, slow)` using only masks, sums/differences,
products and the polarized exponential. After `n` steps coefficients through degree
`2^n - 1` are correct. -/
def iterate (u : ℝ) (T : α → (Matrix C C R)) : ℕ → (Series α (Matrix C C R)) × (Series α (Matrix C C R))
  | 0 => (1, 1)
  | n + 1 =>
    let v := iterate u T n
    let err := v.1 * expo T * v.2 - 1
    ((1 - cut .fast t u 0 err) * v.1,
      v.2 * (1 - cut .slow t u 0 err))

theorem coeff_iterate_empty (u : ℝ) (T : α → (Matrix C C R)) (n : ℕ) :
    coeff 0 (iterate t u T n).1 = 1 ∧ coeff 0 (iterate t u T n).2 = 1 := by
  induction n with
  | zero => simp [iterate]
  | succ n ih => simp [iterate, coeff_cut, ih]

/- Inverse fast factor at speed threshold `u`. -/
def fast (u : ℝ) (T : α → (Matrix C C R)) : (Series α (Matrix C C R)) :=
  ofCoeff fun s => coeff s (iterate t u T s.card).1

/- Inverse slow factor at speed threshold `u`. -/
def slow (u : ℝ) (T : α → (Matrix C C R)) : (Series α (Matrix C C R)) :=
  ofCoeff fun s => coeff s (iterate t u T s.card).2

/- Window series at two thresholds `a,b`. -/
def window (a b : ℝ) (T : α → (Matrix C C R)) : (Series α (Matrix C C R)) :=
  fast t a T * expo T * slow t b T

/- Intermediate expression for the slot-insertion formula `insertWindow`,
with a constant matrix of degree one. -/
def mark (u : ℝ) (T : α → (Matrix C C R)) (L : (Matrix C C R)) : (Series α (Matrix C C R)) :=
  cut .fast t u 1 (fast t u T * expo T * const L * slow t u T)

/- Formula for inserting a slot into the window, using only blocks of that letter of
displacement `≥ a`. -/
def insertWindow (a b : ℝ) (T : α → (Matrix C C R)) (x : α) : (Series α (Matrix C C R)) :=
  let L := mask (fun i j => a ≤ t i - t j) (T x)
  window t a b T * mark t b T L - mark t a T L * window t a b T

/- A term in the correction template. It consists of:
* a window with the slots `slots` and one extra slot at a pad,
* followed (right multiplication) by a high factor with `high` bit slots,
* followed by an optional bit letter. -/

structure Term (B : ℕ) where
  slots : Multiset (Letter B)
  pad : Fin B
  high : ℕ
  extra : Bool

variable {B : ℕ}

namespace Term

theorem ext {x y : Term B} (hs : x.slots = y.slots) (hp : x.pad = y.pad)
    (hh : x.high = y.high) (he : x.extra = y.extra) : x = y := by
  cases x
  cases y
  congr

/- Evaluate a term at the given letter matrices. -/
def eval (a b : ℝ) (T : Letter B → (Matrix C C R)) (e : Term B) : (Matrix C C R) :=
  coeff e.slots (insertWindow t a b T (.pad e.pad)) *
    coeff (Multiset.replicate e.high .bit) (fast t b T) *
    (if e.extra then T .bit else 1)

/- Degree guarantees in the correction template.

The degree bound counts the extra bit factor unconditionally. The pad contributes `1`
to the scaled count but zero to the low count (`Letter.cost`). -/
structure Bounds (m k : ℕ) (e : Term B) : Prop where
  degree : e.slots.card + 1 + e.high + 1 ≤ 2 * k
  scaled : (e.slots.map Letter.scaled).sum + 1 = 2 * m * B
  cost : (e.slots.map Letter.cost).sum ≤ 2 * m * B - m

end Term

/- The correction-template assertion.
An integral linear combination of terms with controlled count and weights,
realizing `Criterion` for all interpretations of the letters. -/
def HasTemplate (B : ℕ) (a b : ℝ) (m k : ℕ) : Prop :=
  ∃ (s : Finset (Term B)) (c : Term B → ℤ),
    s.card ≤ (2 * k + 1) ^ (2 * B + 4) ∧
    (∀ e ∈ s, Term.Bounds m k e) ∧
    (∀ e, (c e).natAbs ≤ 2 ^ (12 * k)) ∧
    ∀ {R : Type*} [Ring R] (T : Letter B → Matrix C C R),
      Criterion t a b m k T (∑ e ∈ s, c e • e.eval t a b T)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Window/Newton.lean -/
section

/- # Quadratic convergence of the clock factorization algorithm

The key estimate on the factorization used for circuit construction: powers of two
degrees are correct after logarithmically many iterations. We also show that the
factorization equation holds in the limit. The only property of the projections used
here is that they sum to the identity and preserve degree. Slope control is proved
separately. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

variable {R α : Type*} [Ring R]

namespace Series

/- Vanishing through degree `n-1`. -/
def Vanishes (n : ℕ) (f : Series α R) : Prop :=
  ∀ s : Multiset α, s.card < n → coeff s f = 0

variable {n m : ℕ} {f g : Series α R}

theorem Vanishes.mul (hf : Vanishes n f) (hg : Vanishes m g) :
    Vanishes (n + m) (f * g) := by
  intro s hs
  rw [coeff_mul]
  apply Multiset.sum_eq_zero
  intro _ hx
  obtain ⟨⟨p, q⟩, h, rfl⟩ := Multiset.mem_map.mp hx
  have hpq : p + q = s := Multiset.mem_antidiagonal.mp h
  change coeff p f * coeff q g = 0
  rw [← hpq, Multiset.card_add] at hs
  by_cases hp : p.card < n
  · rw [hf _ hp, zero_mul]
  · rw [hg _ (by omega), mul_zero]

theorem Vanishes.sub (hf : Vanishes n f) (hg : Vanishes n g) :
    Vanishes n (f - g) := by
  intro s hs
  rw [map_sub, hf _ hs, hg _ hs, sub_self]

theorem Vanishes.add (hf : Vanishes n f) (hg : Vanishes n g) :
    Vanishes n (f + g) := by
  intro s hs
  rw [map_add, hf _ hs, hg _ hs, add_zero]

theorem vanishes_zero (f : Series α R) : Vanishes 0 f := by
  intro _ h
  exact ((Nat.not_lt_zero _) h).elim

theorem Vanishes.mul_left (hf : Vanishes n f) (g : Series α R) : Vanishes n (g * f) := by
  simpa using (vanishes_zero g).mul hf

theorem Vanishes.mul_right (hf : Vanishes n f) (g : Series α R) : Vanishes n (f * g) :=
  hf.mul (vanishes_zero g)

theorem vanishes_one : Vanishes 1 f ↔ coeff 0 f = 0 := by
  simp [Vanishes]

theorem eq_zero_of_vanishes (hf : ∀ n, Vanishes n f) : f = 0 := by
  refine Series.ext fun s => ?_
  rw [map_zero, hf (s.card + 1) s (Nat.lt_succ_self _)]

theorem leftRightInverse (h : f * g = 1) (hf : coeff 0 f = 1) :
    g * f = 1 := by
  apply sub_eq_zero.mp
  apply eq_zero_of_vanishes
  intro n
  induction n with
  | zero => apply vanishes_zero
  | succ n ih =>
    have h₁ : Vanishes 1 (1 - f) := vanishes_one.mpr (by simp [hf])
    have e : (1 - f) * (g * f - 1) = g * f - 1 := by
      rw [sub_mul, one_mul, mul_sub f, ← mul_assoc f, h, one_mul,
        mul_one, sub_self, sub_zero]
    rw [Nat.add_comm, ← e]
    exact h₁.mul ih

end Series

open Series

variable {C : Type*} [Fintype C] [DecidableEq C]

variable (t : C → ℝ) (u : ℝ) (T : α → Matrix C C R)

theorem Series.Vanishes.cut {f : (Series α (Matrix C C R))} {n : ℕ} (h : Vanishes n f)
    (side : Side) : Vanishes n (Window.cut side t u 0 f) := by
  intro s hs
  rw [coeff_cut, h s hs, map_zero]

theorem cut_fast_add_slow (n : ℕ) (f : (Series α (Matrix C C R))) :
    cut .fast t u n f + cut .slow t u n f = f := by
  refine Series.ext fun s => ?_; ext i j
  rw [map_add, coeff_cut, coeff_cut, Matrix.add_apply, mask_apply, mask_apply]
  simp only [Side.allows, ← not_le]
  split <;> simp_all

private theorem quadratic {x p q : Series α R} {n : ℕ}
    (h : Vanishes n (x - 1)) (hp : Vanishes n p) (hq : Vanishes n q)
    (he : p + q = x - 1) :
    Vanishes (n + n) ((1 - p) * x * (1 - q) - 1) := by
  have ex : x = p + q + 1 := by rw [he, sub_add_cancel]
  have e : (1 - p) * x * (1 - q) - 1 =
      p * x * q - p * (x - 1) - (x - 1) * q := by rw [ex]; noncomm_ring
  rw [e]
  exact (((hp.mul_right _).mul hq).sub (hp.mul h)).sub (h.mul hq)

private theorem vanish_error (n : ℕ) : Vanishes (2 ^ n)
    ((iterate t u T n).1 * expo T * (iterate t u T n).2 - 1) := by
  induction n with
  | zero => simp [iterate, vanishes_one]
  | succ n ih =>
    rw [iterate, pow_succ, mul_two]
    simpa only [mul_assoc] using
      quadratic ih (ih.cut t u .fast) (ih.cut t u .slow) (cut_fast_add_slow _ _ _ _)

private theorem stable (n : ℕ) (s : Multiset α) (hs : s.card < 2 ^ n) :
    coeff s (iterate t u T (n + 1)).1 = coeff s (iterate t u T n).1 ∧
    coeff s (iterate t u T (n + 1)).2 = coeff s (iterate t u T n).2 := by
  have h := vanish_error t u T n
  rw [iterate]
  constructor
  · dsimp only
    rw [sub_mul, one_mul, map_sub, (h.cut t u .fast).mul_right _ s hs, sub_zero]
  · dsimp only
    rw [mul_sub, mul_one, map_sub, (h.cut t u .slow).mul_left _ s hs, sub_zero]

/- Quadratic convergence. -/
theorem coeff_iterate (n : ℕ) (s : Multiset α) (hs : s.card < 2 ^ n) :
    coeff s (iterate t u T n).1 = coeff s (fast t u T) ∧
    coeff s (iterate t u T n).2 = coeff s (slow t u T) := by
  have h (k l : ℕ) (hk : s.card < 2 ^ k) (hl : k ≤ l) :
      coeff s (iterate t u T l).1 = coeff s (iterate t u T k).1 ∧
      coeff s (iterate t u T l).2 = coeff s (iterate t u T k).2 := by
    induction l, hl using Nat.le_induction with
    | base => exact ⟨rfl, rfl⟩
    | succ l hl ih =>
      have hh : s.card < 2 ^ l := hk.trans_le (Nat.pow_le_pow_right (by decide) hl)
      obtain ⟨h₁, h₂⟩ := stable t u T l s hh
      rw [h₁, h₂]
      exact ih
  obtain hl | hl := le_total s.card n
  · exact h _ _ (Nat.lt_two_pow_self) hl
  · exact ⟨(h _ _ hs hl).1.symm, (h _ _ hs hl).2.symm⟩

@[simp]
theorem coeff_fast_empty : coeff 0 (fast t u T) = 1 :=
  (coeff_iterate_empty t u T 0).1

@[simp]
theorem coeff_slow_empty : coeff 0 (slow t u T) = 1 :=
  (coeff_iterate_empty t u T 0).2

/- Factorization equation, in terms of the inverse factors. -/
theorem sandwich :
    fast t u T * expo T * slow t u T = 1 := by
  apply sub_eq_zero.mp
  apply eq_zero_of_vanishes
  intro n
  let x := (iterate t u T n).1
  let y := (iterate t u T n).2
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  have ha : Vanishes n (fast t u T - x) := by
    intro s hs
    rw [map_sub, ← (coeff_iterate t u T n s (hs.trans hlt)).1]
    exact sub_self _
  have hb : Vanishes n (slow t u T - y) := by
    intro s hs
    rw [map_sub, ← (coeff_iterate t u T n s (hs.trans hlt)).2]
    exact sub_self _
  have hc : Vanishes n (x * expo T * y - 1) :=
    fun s hs => vanish_error _ _ _ _ s (hs.trans hlt)
  have e :
      fast t u T * expo T * slow t u T - 1 =
        (fast t u T - x) * expo T * slow t u T +
        x * expo T * (slow t u T - y) + (x * expo T * y - 1) := by noncomm_ring
  rw [e]
  exact (((ha.mul_right _).mul_right _).add (hb.mul_left _)).add hc

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Window/Slope.lean -/
section

/- # Slope support

We first record that a grading on a ring induces a grading on its polarized series, given
weights on the colors. We use two such gradings on matrices of cells:

* Here: slope support (on either side of a given threshold), graded by a degree
  which is just the number of slots.
* Later, for the Pot credit calculation: add a second grading by credits.

We prove slope support of the two inverse factors (`fast` and `slow`) and also of the
actual factors, defined here (`fastFactor` and `slowFactor`). -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

open Series

variable {α R : Type*} [Ring R]

namespace Series

variable {ι : Type*} [AddCommMonoid ι]

/- Given a grading of the coefficient ring and weights on the colors,
this says all the coefficients have grade equal to the total weight plus an offset. -/
def Graded (G : ι → AddSubgroup R) (w : Multiset α →+ ι) (d : ι) (f : Series α R) : Prop :=
  ∀ s, coeff s f ∈ G (w s + d)

variable {G : ι → AddSubgroup R} {w : Multiset α →+ ι} {d e : ι} {f g : Series α R}

theorem Graded.sub (hf : Graded G w d f) (hg : Graded G w d g) :
    Graded G w d (f - g) := by
  intro s
  rw [map_sub]
  exact sub_mem (hf s) (hg s)

theorem graded_const {r : R} (h : r ∈ G d) : Graded G w d (const r) := by
  intro s
  rw [coeff_const]
  split
  · subst s; rwa [map_zero, zero_add]
  · exact zero_mem _

variable [SetLike.GradedMonoid G]

theorem graded_one : Graded G w 0 1 :=
  graded_const (SetLike.one_mem_graded G)

theorem Graded.mul (hf : Graded G w d f) (hg : Graded G w e g) :
    Graded G w (d + e) (f * g) := by
  intro s
  rw [coeff_mul]
  apply multiset_sum_mem
  intro _ hx
  obtain ⟨p, h, rfl⟩ := Multiset.mem_map.mp hx
  rw [← Multiset.mem_antidiagonal.mp h, map_add, add_add_add_comm]
  exact SetLike.mul_mem_graded (hf _) (hg _)

theorem Graded.mul_left (hf : Graded G w 0 f) (hg : Graded G w d g) :
    Graded G w d (f * g) := by simpa only [zero_add] using hf.mul hg

theorem Graded.mul_right (hf : Graded G w d f) (hg : Graded G w 0 g) :
    Graded G w d (f * g) := by simpa only [add_zero] using hf.mul hg

/- If `f` has grade 0 and constant coefficient 1, so does its inverse. -/
theorem Graded.inverse (hf : Graded G w 0 f) (h₁ : coeff 0 f = 1) (h : f * g = 1) :
    Graded G w 0 g := by
  have aux (n : ℕ) : ∃ p, Graded G w 0 p ∧ Vanishes n (g - p) := by
    induction n with
    | zero => exact ⟨_, graded_one, vanishes_zero _⟩
    | succ n ih =>
      obtain ⟨p, hp, hv⟩ := ih
      refine ⟨1 - (f - 1) * p, graded_one.sub ((hf.sub graded_one).mul_left hp), ?_⟩
      have e : g - (1 - (f - 1) * p) = (1 - f) * (g - p) := by
        rw [mul_sub, sub_mul _ _ g, one_mul, h, ← neg_sub f 1, neg_mul,
          sub_neg_eq_add, sub_add]
      rw [e, Nat.add_comm]
      exact (vanishes_one.mpr (by simp [h₁])).mul hv
  intro s
  obtain ⟨p, hp, hv⟩ := aux (s.card + 1)
  have he := hv s (Nat.lt_succ_self _)
  rw [map_sub, sub_eq_zero] at he
  rw [he]
  exact hp s

theorem graded_expo {T : α → R} (h : ∀ x, T x ∈ G (w {x})) :
    Graded G w 0 (expo T) := by
  have aux (l : List α) : (l.map T).prod ∈ G (w (l : Multiset α)) := by
    induction l with
    | nil => simpa using SetLike.one_mem_graded G
    | cons x l ih =>
      rw [List.map_cons, List.prod_cons, ← Multiset.cons_coe, ← Multiset.singleton_add, map_add]
      exact SetLike.mul_mem_graded (h x) ih
  intro s
  rw [add_zero, coeff_expo]
  simpa using aux s.toList

end Series

variable {C : Type*}

def Side.possible (side : Side) (u : ℝ) (n : ℕ) (d : ℝ) : Prop :=
  side.allows u n d ∨ (n = 0 ∧ d = 0)

theorem Side.possible.add {side : Side} {u d d' : ℝ} {n n' : ℕ}
    (h : side.possible u n d) (h' : side.possible u n' d') :
    side.possible u (n + n') (d + d') := by
  rcases h with h | ⟨rfl, rfl⟩
  · rcases h' with h' | ⟨rfl, rfl⟩
    · left
      cases side with
      | fast => simpa only [allows, Nat.cast_add, add_mul] using add_le_add h h'
      | slow => simpa only [allows, Nat.cast_add, add_mul] using add_lt_add h h'
    · rw [add_zero, add_zero]
      exact .inl h
  · simpa using h'

/- The slope support grading. -/
def slope (side : Side) (t : C → ℝ) (u : ℝ) (n : ℕ) : AddSubgroup (Matrix C C R) := {
  carrier := {M | ∀ i j, M i j ≠ 0 → side.possible u n (t i - t j)}
  zero_mem' _ _ h := (h rfl).elim
  neg_mem' h i j hne := h i j (by simpa using hne), add_mem' := by
    intro M N h h' i j hne
    by_cases hM : M i j = 0
    · exact h' i j (by simpa [hM] using hne)
    · exact h i j hM }

theorem allows_of_mem_slope {side : Side} {t : C → ℝ} {u : ℝ} {n : ℕ} {M : (Matrix C C R)}
    (h : M ∈ slope side t u n) (hn : n ≠ 0) {i j} (hij : M i j ≠ 0) :
    side.allows u n (t i - t j) :=
  (h i j hij).resolve_right (fun h' => hn h'.1)

variable [Fintype C] [DecidableEq C]

instance (side : Side) (t : C → ℝ) (u : ℝ) :
    SetLike.GradedMonoid (slope (R := R) side t u) where
  one_mem := by
    intro i j h
    have : i = j := by
      by_contra hij
      exact h (by rw [Matrix.one_apply, ite_eq_right hij])
    exact .inr ⟨rfl, by rw [this, sub_self]⟩
  mul_mem := by
    intro n n' M N h h' i j hij
    rw [Matrix.mul_apply] at hij
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
    rw [← sub_add_sub_cancel (t i) (t k) (t j)]
    exact (h i k (left_ne_zero_of_mul hk)).add (h' k j (right_ne_zero_of_mul hk))

/- Slope support of a series. -/
abbrev OnSide (side : Side) (t : C → ℝ) (u : ℝ) (n : ℕ) (f : (Series α (Matrix C C R))) : Prop :=
  Graded (slope side t u) Multiset.cardHom n f

theorem onSide_cut (side : Side) (t : C → ℝ) (u : ℝ) (n : ℕ) (f : (Series α (Matrix C C R))) :
    OnSide side t u n (cut side t u n f) := by
  intro s i j h
  rw [coeff_cut, mask_apply] at h
  split at h
  · exact .inl ‹_›
  · exact (h rfl).elim

theorem OnSide.derivative {side : Side} {t : C → ℝ} {u : ℝ} {f : (Series α (Matrix C C R))}
    (hf : OnSide side t u 0 f) (x : α) : OnSide side t u 1 (D x f) := by
  intro s
  rw [coeff_D]
  simpa using hf (x ::ₘ s)

theorem OnSide.cut_eq {side : Side} {t : C → ℝ} {u : ℝ} {f : (Series α (Matrix C C R))}
    (hf : OnSide side t u 1 f) : cut side t u 1 f = f := by
  refine Series.ext fun s => ?_; ext i j
  rw [coeff_cut, mask_apply]
  by_cases h : coeff s f i j = 0
  · simp [h]
  · exact ite_eq_left (allows_of_mem_slope (hf s) (Nat.succ_ne_zero _) h)

theorem OnSide.cut_fast {t : C → ℝ} {u : ℝ} {f : (Series α (Matrix C C R))}
    (hf : OnSide .slow t u 1 f) : cut .fast t u 1 f = 0 := by
  simpa [hf.cut_eq] using cut_fast_add_slow t u 1 f

theorem OnSide.cut_slow {t : C → ℝ} {u : ℝ} {f : (Series α (Matrix C C R))}
    (hf : OnSide .fast t u 1 f) : cut .slow t u 1 f = 0 := by
  simpa [hf.cut_eq] using cut_fast_add_slow t u 1 f

variable (t : C → ℝ) (u : ℝ) (T : α → Matrix C C R)

/- Actual fast factor (inverse of `fast`). -/
def fastFactor : (Series α (Matrix C C R)) := expo T * slow t u T

/- Actual slow factor (inverse of `slow`). -/
def slowFactor : (Series α (Matrix C C R)) := fast t u T * expo T

theorem fast_mul_fastFactor : fast t u T * fastFactor t u T = 1 := by
  rw [fastFactor, ← mul_assoc, sandwich]

theorem fastFactor_mul_fast : fastFactor t u T * fast t u T = 1 :=
  leftRightInverse (fast_mul_fastFactor ..) (coeff_fast_empty ..)

theorem slowFactor_mul_slow : slowFactor t u T * slow t u T = 1 :=
  sandwich ..

theorem slow_mul_slowFactor : slow t u T * slowFactor t u T = 1 :=
  leftRightInverse (slowFactor_mul_slow ..) (by simp [slowFactor])

theorem factorization : expo T = fastFactor t u T * slowFactor t u T := by
  rw [slowFactor, ← mul_assoc, fastFactor_mul_fast, one_mul]

private theorem onSide_iterate (n : ℕ) :
    OnSide .fast t u 0 (iterate t u T n).1 ∧ OnSide .slow t u 0 (iterate t u T n).2 := by
  induction n with
  | zero =>
    rw [iterate]
    exact ⟨graded_one, graded_one⟩
  | succ n ih =>
    rw [iterate]
    exact ⟨(graded_one.sub (onSide_cut _ t u 0 _)).mul_left ih.1,
      ih.2.mul_left (graded_one.sub (onSide_cut _ t u 0 _))⟩

theorem onSide_fast : OnSide .fast t u 0 (fast t u T) :=
  fun s => (onSide_iterate t u T s.card).1 s

theorem onSide_slow : OnSide .slow t u 0 (slow t u T) :=
  fun s => (onSide_iterate t u T s.card).2 s

theorem onSide_fastFactor : OnSide .fast t u 0 (fastFactor t u T) :=
  (onSide_fast t u T).inverse (coeff_fast_empty ..) (fast_mul_fastFactor ..)

theorem onSide_slowFactor : OnSide .slow t u 0 (slowFactor t u T) :=
  (onSide_slow t u T).inverse (coeff_slow_empty ..) (slow_mul_slowFactor ..)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Window/Cancellation.lean -/
section

/- # Window cancellation

The cancellation theorem for a speed window, in an explicit form used to build a formula.

Here is the calculation in symbols. Write `E = F S` for the two-factor factorization of the
polarized exponential, at threshold `u`. Take the derivative for insertion of a slot at a
letter with matrix `L`. Assuming the letter matrices commute, we have

```
  F⁻¹ F' + S' S⁻¹ = F⁻¹ E' S⁻¹ = S L S⁻¹ = F⁻¹ L F.
```

The two summands have fast and slow slope support respectively, **counting** the extra slot.
Thus `X := F⁻¹ F'` is the fast projection of `S L S⁻¹`. The slow blocks of `L` make no
contribution because both `S` and `S⁻¹` have slow slope support. Now differentiate
`F_a W = F_b`, where `W` is the window on `[a,b)`:

```
  W' = W X_b - X_a W.
```

This expresses `W'` just using the blocks of `L` of displacement `≥ a`.
An analogous formula just uses the blocks of displacement `< b`.

This simplification of the cancellation argument has a further payoff. Since the fast
formula is *explicit* in the projected matrix of the marked slot, we can construct the
correction circuit already syntactically suitable for peeling; no need for a separate
cancellation argument there. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

open Series

variable {C R α : Type*} [Fintype C] [DecidableEq C] [Ring R]

variable (t : C → ℝ) (u a b : ℝ) (T : α → Matrix C C R)

theorem window_eq_fast :
    window t a b T = fast t a T * fastFactor t b T := mul_assoc ..

theorem window_eq_slow :
    window t a b T = slowFactor t a T * slow t b T := rfl

theorem fastFactor_mul_window :
    fastFactor t a T * window t a b T = fastFactor t b T := by
  rw [window_eq_fast, ← mul_assoc, fastFactor_mul_fast, one_mul]

theorem window_mul_fast :
    window t a b T * fast t b T = fast t a T := by
  rw [window_eq_fast, mul_assoc, fastFactor_mul_fast, mul_one]

theorem window_mul_slowFactor :
    window t a b T * slowFactor t b T = slowFactor t a T := by
  rw [window_eq_slow, mul_assoc, slow_mul_slowFactor, mul_one]

theorem slow_mul_window :
    slow t a T * window t a b T = slow t b T := by
  rw [window_eq_slow, ← mul_assoc, slow_mul_slowFactor, one_mul]

/- Fast projection term for slot insertion (also called `mark`). -/
def X : (Matrix C C R) →+ (Series α (Matrix C C R)) where
  toFun L := cut .fast t u 1 (slowFactor t u T * const L * slow t u T)
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add, add_mul]

/- Slow projection term for slot insertion. -/
def Y : (Matrix C C R) →+ (Series α (Matrix C C R)) where
  toFun L := cut .slow t u 1 (fast t u T * const L * fastFactor t u T)
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add, add_mul]

theorem X_apply (L : (Matrix C C R)) :
    X t u T L = cut .fast t u 1 (slowFactor t u T * const L * slow t u T) := rfl

theorem Y_apply (L : (Matrix C C R)) :
    Y t u T L = cut .slow t u 1 (fast t u T * const L * fastFactor t u T) := rfl

variable {u a b}

theorem X_mask (h : a ≤ u) (L : (Matrix C C R)) :
    X t u T (mask (fun i j => a ≤ t i - t j) L) = X t u T L := by
  rw [← sub_eq_zero, ← map_sub, X_apply]
  refine OnSide.cut_fast (((onSide_slowFactor t u T).mul_left (graded_const ?_)).mul_right
    (onSide_slow t u T))
  intro i j hij
  left
  rw [Matrix.sub_apply, mask_apply] at hij
  split at hij
  · exact (hij (sub_self _)).elim
  · rename_i hn
    simpa [Side.allows] using (lt_of_not_ge hn).trans_le h

theorem Y_mask (h : u ≤ b) (L : (Matrix C C R)) :
    Y t u T (mask (fun i j => t i - t j < b) L) = Y t u T L := by
  rw [← sub_eq_zero, ← map_sub, Y_apply]
  refine OnSide.cut_slow (((onSide_fast t u T).mul_left (graded_const ?_)).mul_right
    (onSide_fastFactor t u T))
  intro i j hij
  left
  rw [Matrix.sub_apply, mask_apply] at hij
  split at hij
  · exact (hij (sub_self _)).elim
  · rename_i hn
    simpa [Side.allows] using h.trans (le_of_not_gt hn)

variable (u a b) {T}
variable (hc : ∀ x y, Commute (T x) (T y)) (x : α)
include hc

/- `X = F⁻¹ F'` and `Y = S' S⁻¹` for the marked slot. -/
theorem insertion :
    X t u T (T x) = fast t u T * D x (fastFactor t u T) ∧
    Y t u T (T x) = D x (slowFactor t u T) * slow t u T := by
  have hf : OnSide .fast t u 1 (fast t u T * D x (fastFactor t u T)) :=
    (onSide_fast t u T).mul_left ((onSide_fastFactor t u T).derivative x)
  have hs : OnSide .slow t u 1 (D x (slowFactor t u T) * slow t u T) :=
    ((onSide_slowFactor t u T).derivative x).mul_right (onSide_slow t u T)
  have h : fast t u T * D x (expo T) * slow t u T =
      fast t u T * D x (fastFactor t u T) + D x (slowFactor t u T) * slow t u T := by
    rw [factorization t u, D_mul, mul_add, add_mul, ← mul_assoc _ (fastFactor t u T),
      fast_mul_fastFactor, one_mul, mul_assoc, mul_assoc, slowFactor_mul_slow, mul_one]
  constructor
  · rw [X_apply, slowFactor, mul_assoc (fast t u T), ← D_expo hc, h, map_add, hf.cut_eq,
      hs.cut_fast, add_zero]
  · rw [Y_apply, fastFactor, ← mul_assoc, mul_assoc (fast t u T), ← D_expo' hc, h, map_add,
      hf.cut_slow, hs.cut_eq, zero_add]

theorem D_window_fast :
    D x (window t a b T) =
      window t a b T * X t b T (T x) - X t a T (T x) * window t a b T := by
  rw [(insertion t b hc x).1, (insertion t a hc x).1, ← mul_assoc, window_mul_fast,
    ← fastFactor_mul_window t a b T, D_mul, mul_add, ← mul_assoc, ← mul_assoc,
    fast_mul_fastFactor, one_mul, add_sub_cancel_left]

theorem D_window_slow :
    D x (window t a b T) =
      Y t a T (T x) * window t a b T - window t a b T * Y t b T (T x) := by
  rw [(insertion t a hc x).2, (insertion t b hc x).2, mul_assoc, slow_mul_window,
    ← window_mul_slowFactor t a b T, D_mul, add_mul, mul_assoc, mul_assoc,
    slowFactor_mul_slow, mul_one, add_sub_cancel_right]

/- Inserting a slot into a window coefficient is additive in that letter matrix. -/
theorem window_multilinear (s : Multiset α) :
    ∃ h : (Matrix C C R) →+ (Matrix C C R), ∀ x, coeff (x ::ₘ s) (window t a b T) = h (T x) := by
  let h : (Matrix C C R) →+ (Series α (Matrix C C R)) :=
    { toFun := fun L => window t a b T * X t b T L - X t a T L * window t a b T
      map_zero' := by simp
      map_add' := by intro; simp [mul_add, add_mul, add_sub_add_comm] }
  exact ⟨(coeff s).comp h, fun x => congrArg (coeff s) (D_window_fast t a b hc x)⟩

variable {a b}

/- The projection-based formula used in the correction template is correct. -/
theorem insertWindow_eq (hab : a ≤ b) :
    insertWindow t a b T x = D x (window t a b T) := by
  rw [D_window_fast t a b hc, ← X_mask t T hab, ← X_mask t T (le_refl a)]
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Window/Credit.lean -/
section

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

open Series

variable {C R α : Type*} [Fintype C] [DecidableEq C] [Ring R]

variable (t : C → ℝ) (u a b : ℝ)

section

variable {T : α → Matrix C C R}

/- ## Changing alphabet -/

section

variable {β : Type*} (hc : ∀ x y, Commute (T x) (T y)) (σ : β → α)

theorem pull_cut (side : Side) (n : ℕ) (f : (Series α (Matrix C C R))) :
    pull σ (cut side t u n f) = cut side t u n (pull σ f) := by
  refine Series.ext fun _ => ?_; simp [coeff_cut, coeff_pull]

include hc

theorem pull_iterate (n : ℕ) :
    pull σ (iterate t u T n).1 = (iterate t u (T ∘ σ) n).1 ∧
    pull σ (iterate t u T n).2 = (iterate t u (T ∘ σ) n).2 := by
  induction n with
  | zero => simp [iterate]
  | succ n ih => simp [iterate, pull_mul, pull_cut, pull_expo hc, ih]

theorem pull_fast : pull σ (fast t u T) = fast t u (T ∘ σ) := by
  refine Series.ext fun s => ?_
  simp [coeff_pull, fast, ← (pull_iterate t u hc σ s.card).1]

theorem pull_slow : pull σ (slow t u T) = slow t u (T ∘ σ) := by
  refine Series.ext fun s => ?_
  simp [coeff_pull, slow, ← (pull_iterate t u hc σ s.card).2]

theorem pull_window : pull σ (window t a b T) = window t a b (T ∘ σ) := by
  simp [window, pull_mul, pull_fast t a hc, pull_slow t b hc, pull_expo hc]

end

/- ## Path credits -/

/- The grading from a `Pot`, reindexed. -/
def pathGrade (p : Pot C R) (d : ℕ × ℕ) : AddSubgroup (Matrix C C R) := p.grade d.1 d.2

instance (p : Pot C R) : SetLike.GradedMonoid (pathGrade p) where
  one_mem := p.one_mem
  mul_mem := fun _ _ => p.mul_mem

/- Series graded according to the score `c` for the slots
(and number of slots for the degree). -/
abbrev Scored (p : Pot C R) (c : Multiset α →+ ℕ) (d : ℕ × ℕ) (f : (Series α (Matrix C C R))) : Prop :=
  Graded (pathGrade p) (Multiset.cardHom.prod c) d f

variable {p : Pot C R} {c : Multiset α →+ ℕ}

theorem scored_expo (h : ∀ x, T x ∈ p.grade 1 (c {x})) : Scored p c 0 (expo T) := by
  apply graded_expo
  intro x
  change T x ∈ p.grade (Multiset.card {x}) _
  rw [Multiset.card_singleton]
  exact h x

theorem scored_cut {f : (Series α (Matrix C C R))} {d : ℕ × ℕ} {side : Side} {t : C → ℝ} {u : ℝ} {n : ℕ}
    (hf : Scored p c d f) : Scored p c d (cut side t u n f) :=
  fun s => p.mask_mem _ (hf s)

variable (he : Scored p c 0 (expo T))
include he

private theorem scored_iterate (n : ℕ) :
    Scored p c 0 (iterate t u T n).1 ∧ Scored p c 0 (iterate t u T n).2 := by
  induction n with
  | zero =>
    rw [iterate]
    exact ⟨graded_one, graded_one⟩
  | succ n ih =>
    rw [iterate]
    have h := ((ih.1.mul_left he).mul_left ih.2).sub graded_one
    exact ⟨(graded_one.sub (scored_cut h)).mul_left ih.1,
      ih.2.mul_left (graded_one.sub (scored_cut h))⟩

theorem scored_fast : Scored p c 0 (fast t u T) :=
  fun s => (scored_iterate t u he s.card).1 s

theorem scored_slow : Scored p c 0 (slow t u T) :=
  fun s => (scored_iterate t u he s.card).2 s

theorem scored_fastFactor : Scored p c 0 (fastFactor t u T) :=
  he.mul_left (scored_slow t u he)

theorem scored_slowFactor : Scored p c 0 (slowFactor t u T) :=
  (scored_fast t u he).mul_left he

theorem scored_window : Scored p c 0 (window t a b T) :=
  (scored_slowFactor t a he).mul_left (scored_slow t b he)

variable {a b} (hc : ∀ x y, Commute (T x) (T y)) (hab : a ≤ b) {m : ℕ}
include hc hab

/- Credit gain for one slot, using either of the two masks. -/
theorem scored_slot {x : α}
    (h : mask (fun i j => a ≤ t i - t j) (T x) ∈ p.grade 1 m ∨
         mask (fun i j => t i - t j < b) (T x) ∈ p.grade 1 m) :
    Scored p c (1, m) (D x (window t a b T)) := by
  have hw := scored_window t a b he
  rcases h with h | h
  · rw [D_window_fast t a b hc]
    have hX {u : ℝ} (hu : a ≤ u) : Scored p c (1, m) (X t u T (T x)) := by
      rw [← X_mask t T hu, X_apply]
      exact scored_cut (((scored_slowFactor t u he).mul_left (graded_const h)).mul_right
        (scored_slow t u he))
    exact (hw.mul_left (hX hab)).sub ((hX le_rfl).mul_right hw)
  · rw [D_window_slow t a b hc]
    have hY {u : ℝ} (hu : u ≤ b) : Scored p c (1, m) (Y t u T (T x)) := by
      rw [← Y_mask t T hu, Y_apply]
      exact scored_cut (((scored_fast t u he).mul_left (graded_const h)).mul_right
        (scored_fastFactor t u he))
    exact ((hY hab).mul_right hw).sub (hw.mul_left (hY le_rfl))

private theorem full_credit_aux {low lo mid hi : α}
    (split : T lo + T mid + T hi = T low)
    (hlo : mask (fun i j => a ≤ t i - t j) (T lo) ∈ p.grade 1 m)
    (hmid : c {mid} = 1)
    (hhi : mask (fun i j => t i - t j < b) (T hi) ∈ p.grade 1 m)
    (n : ℕ) (s : Multiset α) (hs : m ≤ n + c s) :
    coeff (Multiset.replicate n low + s) (window t a b T) ∈ p.grade (n + s.card) m := by
  induction n generalizing s with
  | zero =>
    rw [zero_add] at hs
    rw [Multiset.replicate_zero, zero_add, zero_add]
    exact p.mono le_rfl hs (scored_window t a b he s)
  | succ n ih =>
    obtain ⟨_, h⟩ := window_multilinear t a b hc (Multiset.replicate n low + s)
    rw [Multiset.replicate_succ, Multiset.cons_add, h, ← split, map_add, map_add, ← h, ← h, ← h]
    have side {x : α} (hx : Scored p c (1, m) (D x (window t a b T))) :
        coeff (x ::ₘ (Multiset.replicate n low + s)) (window t a b T) ∈
        p.grade (n + 1 + s.card) m :=
      p.mono (show (Multiset.replicate n low + s).card + 1 ≤ _ by
        rw [Multiset.card_add, Multiset.card_replicate, Nat.add_right_comm])
        (Nat.le_add_left _ _) (hx _)
    refine add_mem (add_mem (side (scored_slot t he hc hab (.inl hlo))) ?_)
      (side (scored_slot t he hc hab (.inr hhi)))
    rw [← Multiset.add_cons, Nat.add_right_comm, Nat.add_assoc, ← Multiset.card_cons mid]
    apply ih
    rwa [← Multiset.singleton_add, map_add, hmid, ← Nat.add_assoc]

end

/- ## Application in a window test -/

/- Expanded alphabet, to allow the three extra pieces. -/
private structure Color (p : Pot C R) (pool : Set (Matrix C C R)) where
  val : (Matrix C C R)
  score : ℕ
  mem : val ∈ p.grade 1 score
  pool_mem : val ∈ pool

variable {t a b} {p : Pot C R} {B m : ℕ} {T : Letter B → Matrix C C R}
variable (test : WindowTest t a b m T p)

/- A window coefficient gets full credit if there are at least `m` low slots for the
chosen chunk. -/
theorem full_credit (hab : a ≤ b)
    {s : Multiset (Letter B)} (hs : m ≤ s.count (.low test.chunk)) :
    coeff s (window t a b T) ∈ p.grade s.card m := by
  -- Change alphabet.
  let σ (x : Letter B) : Color p test.pool := ⟨T x, 0, test.letter_mem x, test.letter_pool x⟩
  have hc (x y : Color p test.pool) : Commute x.val y.val := test.commute x.pool_mem y.pool_mem
  let c : Multiset (Color p test.pool) →+ ℕ :=
    Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom Color.score)
  have hscore x : c {x} = x.score := by simp [c]
  have he : Scored p c 0 (expo Color.val) :=
    scored_expo (fun x => by rw [hscore]; exact x.mem)
  change coeff s (window t a b (Color.val ∘ σ)) ∈ _
  obtain ⟨r, rfl⟩ := exists_add_of_le (Multiset.le_count_iff_replicate_le.mp hs)
  rw [← pull_window t a b hc, coeff_pull, Multiset.map_add,
      Multiset.map_replicate, Multiset.card_add, Multiset.card_replicate,
      ← Multiset.card_map σ r]
  exact full_credit_aux t he hc hab
    (lo := ⟨_, _, test.lo_mem, test.lo_pool⟩)
    (mid := ⟨_, _, test.mid_mem, test.mid_pool⟩)
    (hi := ⟨_, _, test.hi_mem, test.hi_pool⟩)
    test.split test.lo_mask_mem (hscore _) test.hi_mask_mem m _ (Nat.le_add_right ..)

include test in
theorem test_scored : Scored p 0 0 (expo T) :=
  scored_expo test.letter_mem

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Window/Span.lean -/
section

/- # Spanning by correction terms

Fix the parameters. We consider matrix expressions depending on a window test, i.e. a
matrix for every test. Our goal is an integral linear combination (with bounded coefficients)
of correction terms, representing the bit modulo a subgroup of errors (tagged + slow) for
every test. We work throughout with the predicate that such a representation exists. This
avoids any large explicit sums; it is easy to give bounds for the magnitudes of coefficients
during recursive expansions.

In this file we show that every fast coefficient of the relevant degrees is representable.
The bit identity will then complete the construction (`Template.lean`). -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

universe u v

open Series

/- Parameters for the spanning proof. `d := 2 * m * B` slots will be assigned. -/
structure Problem (C : Type u) where
  t : C → ℝ
  a : ℝ
  b : ℝ
  ha : 0 < a
  hab : a ≤ b
  B : ℕ
  m : ℕ
  k : ℕ
  hm : 0 < m
  hk : 0 < k
  hk' : k = 2 * (2 * m * B)
  span (i j : C) : t i - t j < ((2 * m * B : ℕ) : ℝ) * b
  terms : Finset (Term B)
  mem_terms (e) : e ∈ terms ↔ Term.Bounds m k e

namespace Series

variable {α R : Type*} [Ring R]

theorem coeff_empty_iterate_D (n : ℕ) (x : α) (f : Series α R) :
    coeff 0 ((D x)^[n] f) = coeff (Multiset.replicate n x) f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, coeff_D, Multiset.replicate_succ]

end Series

namespace Problem

variable {C : Type u} (q : Problem C)

/- Number of slots to assign. -/
def d : ℕ := 2 * q.m * q.B

theorem k_eq : q.k = 2 * q.d := q.hk'

variable [Fintype C] [DecidableEq C]

/- One window test for this problem, including the coefficient ring. -/
structure Test where
  R : Type v
  [ring : Ring R]
  T : Letter q.B → Matrix C C R
  p : Pot C R
  data : WindowTest q.t q.a q.b q.m T p

instance instTestRing.{u_1} :
    {C : Type u_1} → {q : Problem C} → [inst : Fintype C] → [inst_1 : DecidableEq C] → (self : q.Test) → Ring self.R :=
  @Test.ring

/- A matrix for each test. -/
abbrev Family := (x : q.Test) → Matrix C C x.R

/- The error subgroup consists of matrices with full credit, plus matrices of slow
displacement (both of bounded degree). -/
def err (x : q.Test) : AddSubgroup (Matrix C C x.R) :=
  x.p.grade (2 * q.k) q.m ⊔
    (x.p.grade (2 * q.k) 0 ⊓ slope .slow q.t q.a (2 * q.k))

/- A family has a representation by correction terms at a given log cost. -/
def Good (n : ℕ) (f : q.Family) : Prop :=
  ∃ c : Term q.B → ℤ, (∀ e, (c e).natAbs ≤ 2 ^ n) ∧
    ∀ x, f x - ∑ e ∈ q.terms, c e • e.eval q.t q.a q.b x.T ∈ q.err x

variable {q}
variable {f g : q.Family} {n : ℕ}

theorem Test.comm (x : q.Test) (l k : Letter q.B) : Commute (x.T l) (x.T k) :=
  x.data.commute (x.data.letter_pool _) (x.data.letter_pool _)

theorem good_of_err (hf : ∀ x, f x ∈ q.err x) : q.Good n f :=
  ⟨fun _ => 0, by simp, fun x => by simpa using hf x⟩

theorem good_of_term (e : Term q.B) (he : Term.Bounds q.m q.k e)
    (hf : ∀ x, f x = e.eval q.t q.a q.b x.T) : q.Good 0 f := by
  classical
  refine ⟨(fun t => if t = e then 1 else 0), ?_, ?_⟩
  · intro t
    by_cases t = e <;> simp [*]
  · intro x
    simp [ite_smul, (q.mem_terms e).mpr he, hf]

theorem Good.mono (hf : q.Good n f) {n' : ℕ} (h : n ≤ n') : q.Good n' f := by
  obtain ⟨c, hc, hcf⟩ := hf
  exact ⟨c, fun e => (hc e).trans (Nat.pow_le_pow_right (by decide) h), hcf⟩

theorem Good.congr (hf : q.Good n f) (h : ∀ x, f x = g x) : q.Good n g := by
  rwa [← funext h]

theorem Good.neg (hf : q.Good n f) : q.Good n (-f) := by
  obtain ⟨c, hc, hcf⟩ := hf
  refine ⟨(fun e => -c e), by simpa using hc, ?_⟩
  intro x
  simpa [neg_smul, sub_eq_add_neg, add_comm] using neg_mem (hcf x)

theorem Good.add (hf : q.Good n f) (hg : q.Good n g) : q.Good (n + 1) (f + g) := by
  obtain ⟨c, hc, hcf⟩ := hf
  obtain ⟨d, hd, hdg⟩ := hg
  refine ⟨(fun e => c e + d e), fun e => ?_, ?_⟩
  · rw [pow_succ, mul_two]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (hc e) (hd e))
  · intro x
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, add_sub_add_comm]
    exact add_mem (hcf x) (hdg x)

theorem Good.sub (hf : q.Good n f) (hg : q.Good n g) : q.Good (n + 1) (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/- ## Slot assignments -/

section

variable {B : ℕ}

/- Window slots assigning chunks to low and pad respectively. -/
private def slots (r : ℕ) (l p : Multiset (Fin B)) : Multiset (Letter B) :=
  Multiset.replicate r Letter.bit + (l.map Letter.low + p.map Letter.pad)

variable (r : ℕ) (l p : Multiset (Fin B)) (i : Fin B)

private theorem card_slots : (slots r l p).card = r + (l.card + p.card) := by
  simp [slots]

private theorem slots_scaled : ((slots r l p).map Letter.scaled).sum = l.card + p.card := by
  simp [slots, Function.comp_def, Multiset.map_const']

private theorem slots_cost : ((slots r l p).map Letter.cost).sum = l.card := by
  simp [slots, Function.comp_def, Multiset.map_const']

private theorem count_le_slots : l.count i ≤ (slots r l p).count (.low i) := by
  have hinj : Function.Injective (@Letter.low B) := fun _ _ => Letter.low.inj
  rw [slots, Multiset.count_add, Multiset.count_add, Multiset.count_map_eq_count' _ _ hinj]
  exact (Nat.le_add_right ..).trans (Nat.le_add_left ..)

private theorem slots_bit : slots (r + 1) l p = .bit ::ₘ slots r l p := by
  simp [slots, Multiset.replicate_succ]

private theorem slots_low : slots r (i ::ₘ l) p = .low i ::ₘ slots r l p := by
  simp [slots]

private theorem slots_pad : slots r l (i ::ₘ p) = .pad i ::ₘ slots r l p := by
  simp [slots]

end

variable (q)

/- Assign `2*m` slots to every chunk. -/
private def batch : Multiset (Fin q.B) := (2 * q.m) • Finset.univ.val

omit [Fintype C] [DecidableEq C] in
private theorem card_batch : q.batch.card = q.d := by
  simp [batch, d, Multiset.card_nsmul]

omit [Fintype C] [DecidableEq C] in
private theorem count_batch (i : Fin q.B) : q.batch.count i = 2 * q.m := by
  simp [batch, Multiset.count_nsmul, Multiset.count_eq_of_nodup (Finset.nodup _)]

/- Optional extra bit. -/
def tailBit (extra : Bool) : q.Family :=
  fun x => if extra then x.T .bit else 1

/- The basic expression with a window coefficient. -/
private def block (s : Multiset (Letter q.B)) (j : ℕ) (extra : Bool) : q.Family :=
  fun x =>
    coeff s (window q.t q.a q.b x.T) *
    coeff (Multiset.replicate j .bit) (fast q.t q.b x.T) *
    q.tailBit extra x

private theorem block_bit (s : Multiset (Letter q.B)) (j : ℕ) (extra : Bool) (i : Fin q.B) :
    q.block (.bit ::ₘ s) j extra =
      q.block (.low i ::ₘ s) j extra - q.block (.pad i ::ₘ s) j extra := by
  funext x
  obtain ⟨_, h⟩ := window_multilinear q.t q.a q.b x.comm s
  rw [Pi.sub_apply, block, block, block, h, h, h, ← sub_mul, ← sub_mul,
    ← map_sub, x.data.low_sub_pad]

private theorem block_assigned (r j : ℕ) (extra : Bool) (hdeg : r + q.d + j + 1 ≤ 2 * q.k)
    (l p : Multiset (Fin q.B)) (h : l + p = q.batch) :
    q.Good 0 (q.block (slots r l p) j extra) := by
  have hcard : l.card + p.card = q.d := by rw [← Multiset.card_add, h, card_batch]
  by_cases hp : q.m ≤ p.card
  · -- Correction case. We can mark a pad, and low cost is at most d - m.
    obtain ⟨i, hi⟩ := Multiset.card_pos_iff_exists_mem.mp (q.hm.trans_le hp)
    obtain ⟨p, rfl⟩ := Multiset.exists_cons_of_mem hi
    apply good_of_term ⟨slots r l p, i, j, extra⟩
    · rw [Multiset.card_cons] at hp hcard
      constructor
      · rw [card_slots, Nat.add_assoc r, Nat.add_assoc l.card, hcard]
        exact hdeg
      · rw [slots_scaled, Nat.add_assoc]
        exact hcard
      · rw [slots_cost]
        change l.card ≤ q.d - q.m
        omega
    · intro x
      rw [block, slots_pad, Term.eval, insertWindow_eq q.t x.comm _ q.hab]
      rfl
  · -- Kept terms have many lows for every chunk, so have full credit.
    have hlow (i) : q.m ≤ (slots r l p).count (.low i) := by
      apply le_trans _ (count_le_slots ..)
      have he := count_batch q i
      rw [← h, Multiset.count_add] at he
      have := p.count_le_card i
      omega
    apply good_of_err
    intro x
    have hlo := full_credit x.data q.hab (hlow _)
    rw [card_slots, hcard] at hlo
    have hfast :
        coeff (Multiset.replicate j .bit) (fast q.t q.b x.T) ∈ x.p.grade j 0 := by
      have hf := scored_fast q.t q.b (test_scored x.data) (Multiset.replicate j .bit)
      simpa [pathGrade] using hf
    have htail : q.tailBit extra x ∈ x.p.grade 1 0 := by
      rw [tailBit]
      split
      · exact x.data.letter_mem _
      · exact x.p.mono (Nat.zero_le _) le_rfl x.p.one_mem
    exact AddSubgroup.mem_sup_left
      (x.p.mono hdeg le_rfl (x.p.mul_mem (x.p.mul_mem hlo hfast) htail))

private theorem assign (r j : ℕ) (extra : Bool) (hdeg : r + q.d + j + 1 ≤ 2 * q.k)
    (todo l p : Multiset (Fin q.B)) (h : todo + (l + p) = q.batch) :
    q.Good todo.card (q.block (slots (r + todo.card) l p) j extra) := by
  induction todo using Multiset.induction_on generalizing l p with
  | empty =>
    rw [zero_add] at h
    rw [Multiset.card_zero, Nat.add_zero]
    exact block_assigned q r j extra hdeg l p h
  | cons i todo ih =>
    rw [Multiset.card_cons, ← Nat.add_assoc, slots_bit, block_bit q _ _ _ i,
      ← slots_low, ← slots_pad]
    rw [Multiset.cons_add] at h
    apply Good.sub <;> apply ih <;> simpa using h

private theorem block_high (i j : ℕ) (extra : Bool)
    (h : q.k ≤ i + j) (hdeg : i + j + 1 ≤ 2 * q.k) :
    q.Good q.d (q.block (Multiset.replicate i .bit) j extra) := by
  by_cases hi : q.d ≤ i
  · -- Enough window slots for all the assignments.
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hi
    simpa [slots, card_batch] using assign q r j extra hdeg q.batch 0 0 (by simp)
  · -- Too many slots above speed b, so this term vanishes.
    rw [q.k_eq] at h
    have hj : q.d < j := by omega
    apply good_of_err
    intro x
    have hz : coeff (Multiset.replicate j .bit) (fast q.t q.b x.T) = 0 := by
      have hs : coeff (Multiset.replicate j .bit) (fast q.t q.b x.T) ∈ slope .fast q.t q.b j := by
        simpa using onSide_fast q.t q.b x.T (Multiset.replicate j .bit)
      ext u v
      rw [Matrix.zero_apply]
      by_contra hne
      have hle : (j : ℝ) * q.b ≤ q.t u - q.t v :=
        allows_of_mem_slope hs (by omega) hne
      have hlt : q.t u - q.t v < (j : ℝ) * q.b :=
        (q.span u v).trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le)
          (q.ha.le.trans q.hab))
      exact hlt.not_ge hle
    rw [block, hz, mul_zero, zero_mul]
    exact zero_mem _

/- ## Representability of the fast coefficients -/

/- Split slots in the identity `U_a = W * U_b` (`U` denotes `fast`).
Assign `i` to the window, `j` to `U_b`, with `n` more slots. -/
private theorem split_fast (extra : Bool) (i j n : ℕ)
    (h : q.k ≤ i + j + n) (hdeg : i + j + n < 2 * q.k) :
    q.Good (q.d + n) fun x =>
      coeff (Multiset.replicate n .bit)
        ((D .bit)^[i] (window q.t q.a q.b x.T) * (D .bit)^[j] (fast q.t q.b x.T)) *
      q.tailBit extra x := by
  induction n generalizing i j with
  | zero =>
    simp only [Multiset.replicate_zero, coeff_mul_empty, coeff_empty_iterate_D]
    exact block_high q i j extra h hdeg
  | succ n ih =>
    apply ((ih (i + 1) j (by omega) (by omega)).add (ih i (j + 1) (by omega) (by omega))).congr
    intro x
    rw [Multiset.replicate_succ, ← coeff_D, D_mul, map_add, add_mul, Pi.add_apply,
      Function.iterate_succ_apply', Function.iterate_succ_apply']

/- Fast coefficients of relevant degrees can be represented by the correction terms,
with or without a trailing bit. -/
theorem good_fast (extra : Bool) (n : ℕ) (h : q.k ≤ n) (hdeg : n < 2 * q.k) :
    q.Good (3 * q.k) fun x =>
      coeff (Multiset.replicate n .bit) (fast q.t q.a x.T) * q.tailBit extra x := by
  have hcost : q.d + n ≤ 3 * q.k := by have := q.k_eq; omega
  simpa [window_mul_fast] using (split_fast q extra 0 0 n (by omega) (by omega)).mono hcost

end Problem

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Window/Counting.lean -/
section

/- # Counting bounds

Two key counting estimates for circuit construction. The elementary bounded-multiplicities
encoding gives a sufficient bound in both cases. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

variable {α : Type*} [DecidableEq α] {n B : ℕ}

private def counts (s : Multiset α) (h : s.card ≤ n) : α → Fin (n + 1) :=
  fun x => ⟨s.count x, Nat.lt_succ_of_le ((s.count_le_card x).trans h)⟩

private theorem counts_inj {s t : Multiset α} {hs : s.card ≤ n} {ht : t.card ≤ n}
    (e : counts s hs = counts t ht) : s = t :=
  Multiset.ext.mpr fun x => congrArg Fin.val (congrFun e x)

/- Bound on the number of distinct antidiagonal terms, for coefficient calculation. -/
theorem card_antidiagonal_le [Fintype α] {s : Multiset α} (h : s.card ≤ n) :
    s.antidiagonal.toFinset.card ≤ (n + 1) ^ Fintype.card α := by
  have ha (x : s.antidiagonal.toFinset) : x.val.1 + x.val.2 = s :=
    Multiset.mem_antidiagonal.mp (Multiset.mem_toFinset.mp x.property)
  have hc (x : s.antidiagonal.toFinset) : x.val.1.card ≤ n :=
    calc
      _ ≤ x.val.1.card + x.val.2.card := Nat.le_add_right _ _
      _ ≤ n := by rw [← Multiset.card_add, ha]; exact h
  let f := fun x => counts _ (hc x)
  have hi : Function.Injective f := by
    intro x y e
    have e₁ := counts_inj e
    have eq := (ha x).trans (ha y).symm
    rw [e₁] at eq
    exact Subtype.ext (Prod.ext e₁ (add_left_cancel eq))
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective _ hi

/- The universe of possible template terms is finite with controlled size. -/
theorem exists_term_finset (m k : ℕ) (hk : 0 < k) (hB : B ≤ 2 * k) :
    ∃ s : Finset (Term B), (∀ e, e ∈ s ↔ Term.Bounds m k e) ∧
      s.card ≤ (2 * k + 1) ^ (2 * B + 4) := by
  let P (e : Term B) := Term.Bounds m k e
  let f (x : Subtype P) :
      ((Letter B → Fin (2 * k + 1)) × Fin B × Fin (2 * k + 1) × Bool) :=
    (counts x.val.slots (by have := x.property.degree; omega),
      x.val.pad, ⟨x.val.high, by have := x.property.degree; omega⟩, x.val.extra)
  have hi : Function.Injective f := by
    intro x y h
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at h
    exact Subtype.ext (Term.ext (counts_inj h.1) h.2.1 h.2.2.1 h.2.2.2)
  let := Fintype.ofInjective f hi
  refine ⟨Finset.univ.map (Function.Embedding.subtype P), ?_, ?_⟩
  · intro e
    simp [P]
  have h := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Letter.card] at h
  rw [Finset.card_map, Finset.card_univ]
  apply h.trans
  rw [show 2 * B + 4 = 2 * B + 1 + (1 + (1 + 1)) by omega, pow_add _ (2 * B + 1)]
  apply Nat.mul_le_mul_left
  rw [pow_add, pow_add, pow_one]
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Window/Template.lean -/
section

/- # The bit identity and correction template

We derive the bit identity using a Pascal recurrence in place of explicit coefficients.
Writing `M` for the idempotent bit matrix, `D` for insertion of a bit slot,
`E` for the polarized exponential and `U` for the inverse fast factor at speed `a`,
set

```
  H(i,j) = [(D^j U) E]_i          f(i,j) = H(i,j) M
```

where `[_]_i` takes the coefficient at `i` bit slots. As `D E = E M`, we have

```
  H(i+1,j) = H(i,j+1) + f(i,j)
  f(i+1,j) = f(i,j+1) + f(i,j).
```

Using the second identity:

* Expand `M = f(0,0)` up to the diagonal `i+j=2k-1`.
* If `j ≥ k`, expand `f(i,j)` going down in `i`, to the axis `i=0`, staying in
  `j ≥ k` and `i+j < 2k`. On this axis `f(0,j) = [U]_j M`.
* Similarly if `i ≥ k` expand to the axis `j=0`. Now

```
  f(i,0) = H(i,0) - [U]_i (1-M)
```

since `H(i,j)(1-M)` is constant on diagonals, by the first recurrence. And
`H(i,0) = [U E]_i` is a slow coefficient.

This expresses `M` using only slow coefficients and the terms `[U]_i`, `[U]_i M` for
`k ≤ i < 2k`. Applying the spanning results gives the desired correction template. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

universe u v

open Series

variable {C : Type u} [Fintype C] [DecidableEq C]

namespace Problem

noncomputable section

variable (q : Problem C)

private def bit : q.Family :=
  fun x => x.T .bit

private theorem bit_idem : q.bit * q.bit = q.bit :=
  funext fun x => x.data.idem

private def H (i j : ℕ) : q.Family :=
  fun x => coeff (Multiset.replicate i .bit)
    ((D .bit)^[j] (fast q.t q.a x.T) * expo x.T)

private def f (i j : ℕ) : q.Family := q.H i j * q.bit

private theorem H_step (i j : ℕ) :
    q.H (i + 1) j = q.H i (j + 1) + q.f i j := by
  funext x
  rw [H, Multiset.replicate_succ, ← coeff_D, D_mul, D_expo x.comm, ← mul_assoc, map_add,
      coeff_mul_const, Pi.add_apply, H, Function.iterate_succ_apply']
  rfl

private theorem f_step (i j : ℕ) :
    q.f (i + 1) j = q.f i (j + 1) + q.f i j := by
  rw [f, H_step, add_mul, f, mul_assoc, bit_idem]
  rfl

private theorem H_diagonal (i j : ℕ) :
    q.H i j * (1 - q.bit) = q.H 0 (i + j) * (1 - q.bit) := by
  induction i generalizing j with
  | zero => rw [zero_add]
  | succ i ih =>
    rw [H_step, add_mul, ih, Nat.add_right_comm, Nat.add_assoc, f, mul_assoc,
        mul_sub q.bit 1, mul_one, bit_idem, sub_self, mul_zero, add_zero]

private theorem f_axis (i : ℕ) : q.f i 0 = q.H i 0 - (q.H 0 i - q.f 0 i) := by
  have e := q.H_diagonal i 0
  rw [Nat.add_zero, mul_sub, mul_one, mul_sub, mul_one] at e
  rw [f, f, ← e, sub_sub_cancel]

private theorem H_zero (j : ℕ) (x : q.Test) :
    q.H 0 j x = coeff (Multiset.replicate j .bit) (fast q.t q.a x.T) := by
  simp [H, coeff_empty_iterate_D]

private theorem good_f_zero (j : ℕ) (hj : q.k ≤ j) (h : j < 2 * q.k) :
    q.Good (3 * q.k) (q.f 0 j) := by
  apply (q.good_fast true j hj h).congr
  intro x
  rw [f, Pi.mul_apply, H_zero]
  rfl

private theorem good_slow (i n : ℕ) (hi : q.k ≤ i) (h : i < 2 * q.k) :
    q.Good n (q.H i 0) := by
  apply good_of_err
  intro x
  apply AddSubgroup.mem_sup_right
  constructor
  · apply x.p.mono h.le le_rfl
    have hs := scored_slowFactor q.t q.a (test_scored x.data) (Multiset.replicate i .bit)
    change coeff (Multiset.replicate i .bit) (slowFactor q.t q.a x.T) ∈ x.p.grade i 0
    simpa [pathGrade] using hs
  · have hs : q.H i 0 x ∈ slope .slow q.t q.a i := by
      change coeff (Multiset.replicate i .bit) (slowFactor q.t q.a x.T) ∈ _
      simpa using onSide_slowFactor q.t q.a x.T (Multiset.replicate i .bit)
    intro u v huv
    left
    have hlt : q.t u - q.t v < (i : ℝ) * q.a :=
      allows_of_mem_slope hs (q.hk.trans_le hi).ne' huv
    exact hlt.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.le) q.ha.le)

private theorem good_f_right (i j : ℕ) (hj : q.k ≤ j) (h : i + j < 2 * q.k) :
    q.Good (3 * q.k + i) (q.f i j) := by
  induction i generalizing j with
  | zero => exact good_f_zero q j hj (by omega)
  | succ i ih =>
    rw [f_step]
    exact (ih (j + 1) (by omega) (by omega)).add (ih j hj (by omega))

private theorem good_f_left (i j : ℕ) (hi : q.k ≤ i) (h : i + j < 2 * q.k) :
    q.Good (3 * q.k + 2 + j) (q.f i j) := by
  induction j generalizing i with
  | zero =>
    rw [f_axis, Nat.add_zero]
    rw [Nat.add_zero] at h
    exact (good_slow q i (3 * q.k + 1) hi h).sub
      (((q.good_fast false i hi h).congr (g := q.H 0 i) (by
        intro x; simp [H_zero, tailBit])).sub (good_f_zero q i hi h))
  | succ j ih =>
    rw [eq_sub_of_add_eq (f_step q i j).symm]
    exact (ih (i + 1) (by omega) (by omega)).sub (ih i hi (by omega))

private theorem good_f (i j n : ℕ) (h : i + j + n + 1 = 2 * q.k) :
    q.Good (6 * q.k + n) (q.f i j) := by
  induction n generalizing i j with
  | zero =>
    by_cases hi : q.k ≤ i
    · exact (good_f_left q i j hi (by omega)).mono (by omega)
    · exact (good_f_right q i j (by omega) (by omega)).mono (by omega)
  | succ n ih =>
    rw [eq_sub_of_add_eq' (f_step q i j).symm]
    exact (ih (i + 1) j (by omega)).sub (ih i (j + 1) (by omega))

private theorem good_bit : q.Good (12 * q.k) q.bit := by
  have := q.hk
  apply ((good_f q 0 0 (2 * q.k - 1) (by omega)).mono (n' := 12 * q.k) (by omega)).congr
  intro x
  simp [f, H_zero]

private theorem to_template (hcard : q.terms.card ≤ (2 * q.k + 1) ^ (2 * q.B + 4)) :
    HasTemplate.{u, v} q.t q.B q.a q.b q.m q.k := by
  obtain ⟨c, hc, herr⟩ := good_bit.{u, v} q
  refine ⟨q.terms, c, hcard, fun e => (q.mem_terms e).mp, hc, ?_⟩
  intro R _ T p test
  let x : q.Test := ⟨R, T, p, test⟩
  obtain ⟨z, hz, y, hy, heq⟩ := AddSubgroup.mem_sup.mp (herr x)
  refine ⟨z, hz, y, hy.1, heq.symm, ?_⟩
  intro i j hij
  have := q.hk
  have h := allows_of_mem_slope hy.2 (by omega) hij
  simpa [Side.allows] using h

end

end Problem

/- Existence of the single-window correction template. The displacement span bound ensures
that sufficiently high coefficients above the window vanish. -/
theorem hasTemplate {t : C → ℝ} {a b : ℝ} {B m k : ℕ}
    (hm : 0 < m) (hB : 0 < B) (hk : k = 4 * m * B) (ha : 0 < a) (hab : a ≤ b)
    (hspan : ∀ i j, t i - t j < (2 * (m : ℝ) * B) * b) :
    HasTemplate t B a b m k := by
  have hBk : B ≤ k := by
    rw [hk]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hm)
  have hkpos := hB.trans_le hBk
  obtain ⟨terms, hmem, hcard⟩ := exists_term_finset m k hkpos (show B ≤ 2 * k by omega)
  let q : Problem C :=
    { t, a, b, ha, hab, B, m, k, hm, terms
      hk := hkpos
      hk' := by rw [hk, ← mul_assoc, ← mul_assoc]; rfl
      span := by simpa using hspan
      mem_terms := hmem }
  exact q.to_template hcard

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Formula/Rep.lean -/
section

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula

/- An instance of the formula construction. -/
structure Setup extends Params where
  C : Type
  [finite : Fintype C]
  [dec : DecidableEq C]
  t : C → ℝ
  cells : (Fintype.card C : ℝ) ≤ Real.exp ((B : ℝ) ^ 4)
  span (i j : C) : t i - t j ≤ 4 / q

instance instSetupFinite :
    (self : Setup) → Fintype self.C :=
  @Setup.finite

instance instSetupDec :
    (self : Setup) → DecidableEq self.C :=
  @Setup.dec

/- Base of the quasi-polynomial bounds. Covers `100`, the number of blocks,
and `(2k+1)^(number of letters)` for the number of submultisets that can
participate in a single convolution coefficient. -/
def Setup.base (p : Setup) : ℕ :=
  max (max 100 (Fintype.card p.C ^ 2)) ((2 * p.k + 1) ^ (2 * p.B + 4))

lemma Setup.base_ge (p : Setup) : 100 ≤ p.base :=
  le_trans (le_max_left ..) (le_max_left ..)

lemma Setup.base_pos (p : Setup) : 0 < p.base := by
  have := p.base_ge
  omega

lemma Setup.blocks_le_base (p : Setup) : Fintype.card p.C ^ 2 ≤ p.base :=
  le_trans (le_max_right ..) (le_max_left ..)

/- An assignment of letter matrices. -/
structure Input (p : Setup) where
  R : Type
  [ring : Ring R]
  T : Letter p.B → Matrix p.C p.C R

instance instInputRing :
    {p : Setup} → (self : Input p) → Ring self.R :=
  @Input.ring

/- Families of matrices on inputs. -/
abbrev Val (p : Setup) := ∀ τ : Input p, Matrix p.C p.C τ.R

/- Certification predicate for blocks. -/
def Mark {p : Setup} (i j : p.C) (l : Letter p.B) : Prop :=
  l.isPad ∧ p.a ≤ p.t i - p.t j

/- Charges that add under multiplication. The last component indicates
a force *requirement*, the others are for sizes. -/

structure Charge where
  deg : ℕ
  low : ℕ
  scaled : ℕ
  force : Prop

namespace Charge

theorem ext {x y : Charge} (hd : x.deg = y.deg) (hl : x.low = y.low)
    (hs : x.scaled = y.scaled) (hf : x.force ↔ y.force) : x = y := by
  cases x
  cases y
  congr
  exact propext hf

instance : Zero Charge := ⟨⟨0, 0, 0, False⟩⟩

instance : Add Charge := ⟨fun x y =>
  ⟨x.deg + y.deg, x.low + y.low, x.scaled + y.scaled, x.force ∨ y.force⟩⟩

@[simp] lemma zero_deg : (0 : Charge).deg = 0 := rfl
@[simp] lemma zero_low : (0 : Charge).low = 0 := rfl
@[simp] lemma zero_scaled : (0 : Charge).scaled = 0 := rfl
@[simp] lemma zero_force : ¬ (0 : Charge).force := not_false

@[simp] lemma add_deg (x y : Charge) : (x + y).deg = x.deg + y.deg := rfl
@[simp] lemma add_low (x y : Charge) : (x + y).low = x.low + y.low := rfl
@[simp] lemma add_scaled (x y : Charge) : (x + y).scaled = x.scaled + y.scaled := rfl
@[simp] lemma add_force (x y : Charge) : (x + y).force ↔ x.force ∨ y.force := .rfl

instance : AddCommMonoid Charge := {
  nsmul := nsmulRec
  zero_add _ := by apply Charge.ext <;> simp, add_zero _ := by apply Charge.ext <;> simp, add_assoc _ _ _ := by apply Charge.ext <;> simp [add_assoc, or_assoc], add_comm _ _ := by apply Charge.ext <;> simp [add_comm, or_comm] }

end Charge

variable {p : Setup}

/- Certificate of representability, using an arbitrary capacity `v`
for convenience with adding formulas. -/
structure Cert (v : ℕ) (c : Charge) (x : Val p) (f : Expr p.C (Letter p.B)) : Prop where
  deg : f.deg (fun _ => 1) ≤ c.deg
  cost : f.deg Letter.cost ≤ c.low
  homogeneous : f.Homogeneous Letter.scaled c.scaled
  forces : c.force → f.Forces Mark
  leaves : f.leaves ≤ v * c.deg
  mass : f.mass ≤ v ^ c.deg
  eq (τ : Input p) : f.eval τ.T = x τ

/- Representability in `n` rounds. -/
def Rep (n : ℕ) (c : Charge) (x : Val p) : Prop :=
  ∃ f, Cert (p.base ^ n) c x f

namespace Rep

variable {n : ℕ} {c d : Charge} {x y : Val p}

lemma weaken (h : Rep n c x) (hdeg : c.deg ≤ d.deg) (hlow : c.low ≤ d.low)
    (hscaled : c.scaled = d.scaled) (hforce : d.force → c.force) : Rep n d x := by
  have hp : 1 ≤ p.base ^ n := one_le_pow₀ p.base_pos
  obtain ⟨f, hf⟩ := h
  exact ⟨f, {
    deg := hf.deg.trans hdeg
    cost := hf.cost.trans hlow
    homogeneous := hscaled ▸ hf.homogeneous
    forces := fun hd => hf.forces (hforce hd)
    leaves := hf.leaves.trans (Nat.mul_le_mul_left _ hdeg)
    mass := hf.mass.trans (pow_le_pow_right₀ hp hdeg)
    eq := hf.eq
  }⟩

private lemma increase {v w : ℕ} {f : Expr p.C (Letter p.B)}
    (h : Cert v c x f) (hle : v ≤ w) : Cert w c x f :=
  { h with
    leaves := h.leaves.trans (Nat.mul_le_mul_right _ hle)
    mass := h.mass.trans (Nat.pow_le_pow_left hle _) }

lemma mono {n' : ℕ} (h : Rep n c x) (hle : n ≤ n') : Rep n' c x := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, increase hf (pow_le_pow_right₀ p.base_pos hle)⟩

lemma zero : Rep n c (0 : Val p) := by
  refine ⟨.diag 0 (fun _ => false), ?_⟩
  constructor
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Or.inl rfl
  · exact fun _ => rfl
  · exact Nat.zero_le _
  · exact one_le_pow₀ (one_le_pow₀ p.base_pos)
  · simp [Expr.eval]

private lemma add_cert {v w : ℕ} {f g : Expr p.C (Letter p.B)}
    (hf : Cert v c x f) (hg : Cert w c y g) (hc : 0 < c.deg) :
    Cert (v + w) c (x + y) (f.add g) where
  deg := max_le hf.deg hg.deg
  cost := max_le hf.cost hg.cost
  homogeneous := And.intro hf.homogeneous hg.homogeneous
  forces h := And.intro (hf.forces h) (hg.forces h)
  leaves := by
    rw [add_mul]
    exact add_le_add hf.leaves hg.leaves
  mass := (add_le_add hf.mass hg.mass).trans (pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) hc.ne')
  eq τ := by rw [Pi.add_apply, Expr.eval, hf.eq, hg.eq]

/- One round can pay for a sum in positive degree. -/
lemma sum {ι : Type*} {s : Finset ι} {u : ι → Val p}
    (hc : 0 < c.deg) (hs : s.card ≤ p.base)
    (hu : ∀ i ∈ s, Rep n c (u i)) :
    Rep (n + 1) c (∑ i ∈ s, u i) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.sum_empty]
    exact zero
  have h : ∃ f, Cert (p.base ^ n * s.card) c (∑ i ∈ s, u i) f := by
    clear hs
    induction hne using Finset.Nonempty.cons_induction with
    | singleton i => simpa [Rep] using hu i (Finset.mem_singleton_self i)
    | cons i s hi _ ih =>
        obtain ⟨f, hf⟩ := hu i (by simp)
        obtain ⟨g, hg⟩ := ih (fun j hj => hu j (by simp [hj]))
        rw [Finset.sum_cons, Finset.card_cons, mul_add, mul_one, add_comm _ (p.base ^ n)]
        exact ⟨_, add_cert hf hg hc⟩
  obtain ⟨f, hf⟩ := h
  refine ⟨f, increase hf ?_⟩
  rw [pow_succ]
  exact Nat.mul_le_mul_left _ hs

lemma add (hc : 0 < c.deg) (hx : Rep n c x) (hy : Rep n c y) :
    Rep (n + 1) c (x + y) := by
  obtain ⟨f, hf⟩ := hx
  obtain ⟨g, hg⟩ := hy
  refine ⟨_, increase (add_cert hf hg hc) ?_⟩
  rw [← mul_two, pow_succ]
  exact Nat.mul_le_mul_left _ (by have := p.base_ge; omega)

open Expr

/- Products are free; both budgets scale by degree as required. -/
lemma mul (hx : Rep n c x) (hy : Rep n d y) :
    Rep n (c + d) (x * y) := by
  obtain ⟨f, hf⟩ := hx
  obtain ⟨g, hg⟩ := hy
  refine ⟨f.mul g, ?_⟩
  constructor
  · exact add_le_add hf.deg hg.deg
  · exact add_le_add hf.cost hg.cost
  · exact ⟨_, _, rfl, hf.homogeneous, hg.homogeneous⟩
  · exact Or.imp hf.forces hg.forces
  · rw [Charge.add_deg, mul_add]
    exact add_le_add hf.leaves hg.leaves
  · rw [Charge.add_deg, pow_add]
    exact Nat.mul_le_mul hf.mass hg.mass
  · intro τ
    rw [Pi.mul_apply, eval, hf.eq, hg.eq]

lemma diag (z : ℤ) (hz : z.natAbs ≤ 1) (b : p.C → Bool) :
    Rep (p := p) n 0 (fun τ => Matrix.diagonal fun i => if b i then (z : τ.R) else 0) := by
  refine ⟨.diag z b, ?_⟩
  constructor
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Or.inr rfl
  · exact False.elim
  · exact Nat.zero_le _
  · simpa [mass] using hz
  · intro τ
    simp [eval]

lemma one : Rep n 0 (1 : Val p) := by
  convert diag (p := p) (n := n) 1 le_rfl (fun _ => true) using 1
  funext τ
  simp

lemma neg (hx : Rep n c x) : Rep n c (-x) := by
  have h : Rep n 0 (-1 : Val p) := by
    convert diag (p := p) (n := n) (-1) le_rfl (fun _ => true) using 1
    funext τ
    ext i j
    by_cases h : i = j <;> simp [h]
  simpa using h.mul hx

/- Pay a round for an integer coefficient, with allowance according to degree. -/
lemma zsmul (hx : Rep n c x) (z : ℤ) (hz : z.natAbs ≤ p.base ^ c.deg) :
    Rep (n + 1) c (z • x) := by
  let a : Expr p.C (Letter p.B) := .diag z (fun _ => true)
  have ha : a.mass ≤ p.base ^ c.deg := max_le (one_le_pow₀ p.base_pos) hz
  obtain ⟨f, hf⟩ := hx
  refine ⟨a.mul f, ?_⟩
  constructor
  · simpa [Expr.deg, a] using hf.deg
  · simpa [Expr.deg, a] using hf.cost
  · exact ⟨0, _, zero_add _, Or.inr rfl, hf.homogeneous⟩
  · exact fun h => Or.inr (hf.forces h)
  · simpa [Expr.leaves, a] using
      hf.leaves.trans (Nat.mul_le_mul_right _ (pow_le_pow_right₀ p.base_pos (Nat.le_succ n)))
  · rw [pow_succ', mul_pow]
    exact Nat.mul_le_mul ha hf.mass
  · intro τ
    have hae : a.eval τ.T = z • 1 := by
      ext i j
      by_cases h : i = j <;> simp [a, eval, h]
    rw [Pi.smul_apply, Expr.eval, hae, smul_mul_assoc, one_mul, hf.eq]

lemma nsmul (hx : Rep n c x) (k : ℕ) (hk : k ≤ p.base ^ c.deg) :
    Rep (n + 1) c (k • x) := by
  simpa using hx.zsmul k hk

private lemma of_blocks (hc : 0 < c.deg)
    (h : ∀ i j, Rep n c (fun τ => Matrix.single i j (x τ i j))) :
    Rep (n + 1) c x := by
  have he : x = ∑ ij : p.C × p.C, fun τ => Matrix.single ij.1 ij.2 (x τ ij.1 ij.2) := by
    funext τ
    rw [Finset.sum_apply, Fintype.sum_prod_type]
    exact Matrix.matrix_eq_sum_single _
  rw [he]
  exact sum hc (by simpa [pow_two] using p.blocks_le_base) (fun _ _ => h _ _)

private lemma mask_of_blocks (hc : 0 < c.deg)
    (P : p.C → p.C → Prop)
    (h : ∀ i j, P i j → Rep n c (fun τ => Matrix.single i j (x τ i j))) :
    Rep (n + 1) c (fun τ => mask P (x τ)) := by
  apply of_blocks hc
  intro i j
  simp only [mask_apply]
  by_cases hp : P i j
  · simpa [hp] using h i j hp
  · simp only [hp, ↓reduceIte, Matrix.single_zero]
    exact zero

/- Arbitrary masking at a cost of one round. Sum only the selected blocks;
first project input then project output by diagonal selectors. -/
lemma masked (hx : Rep n c x) (hc : 0 < c.deg) (P : p.C → p.C → Prop) :
    Rep (n + 1) c (fun τ => mask P (x τ)) := by
  have e (i : p.C) : Rep (p := p) n 0 (fun _ => Matrix.single i i 1) := by
    convert diag (p := p) (n := n) 1 le_rfl (fun j => decide (i = j)) using 1
    funext τ
    ext r s
    simp [Matrix.single_apply, Matrix.diagonal_apply]
    grind
  apply mask_of_blocks hc
  intro i j _
  convert ((e i).mul hx).mul (e j) using 1
  · simp
  · funext τ
    simp

private lemma block (i j : p.C) (l : Letter p.B) (P : Prop) (h : P → Mark i j l) :
    Rep (p := p) 0 ⟨1, l.cost, l.scaled, P⟩
      (fun τ => Matrix.single i j (τ.T l i j)) := by
  refine ⟨.block i j l, ?_⟩
  constructor
  · exact le_rfl
  · exact le_rfl
  · rfl
  · exact h
  · simp [Expr.leaves]
  · simp [mass]
  · simp [Expr.eval]

lemma letter (l : Letter p.B) : Rep (p := p) 1 ⟨1, l.cost, l.scaled, False⟩ (fun τ => τ.T l) :=
  of_blocks Nat.zero_lt_one fun i j => block i j l False False.elim

/- Crucial starting point for Peel: retain just pad blocks with displacement at least `a`.
This is when we gain a forcing witness. -/
lemma masked_pad (j : Fin p.B) :
    Rep (p := p) 1 ⟨1, 0, 1, True⟩
      (fun τ => mask (fun i j => p.a ≤ p.t i - p.t j) (τ.T (.pad j))) :=
  mask_of_blocks (x := fun τ : Input p => τ.T (.pad j)) Nat.zero_lt_one _
    fun i i' hi => block i i' (.pad j) True fun _ => ⟨⟨j, rfl⟩, hi⟩

end Rep

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Formula/Packed.lean -/
section

/- # Computing series coefficients

Here we extend the representability calculus to packed data — all coefficients of
a series up to a certain degree. Product of series costs two rounds: one to sum
over distinct terms, one for the binomial multiplicities. It is helpful to allow
an overall extra charge, since we need to compute the expression with a marked
extra slot.

Then we apply this to the Newton iteration of Window. As it already uses products,
addition/subtraction, and masks, this is fairly direct, taking a bit of care with degree
zero. For convergence we appeal to the quadratic accuracy theorem. Thus our use of the
Newton method rather than the paper's degree-by-degree recursion simplifies formula
complexity control. Our bounds on the number of letter operations are quasi-polynomial in the
application; we don't need polynomial bounds in the arguments of the paper's window circuits
lemma. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula

open Window Series

/- Charges associated to a multiset of slots. -/
def charge {B : ℕ} (s : Multiset (Letter B)) : Charge :=
  ⟨s.card, (s.map Letter.cost).sum, (s.map Letter.scaled).sum, False⟩

@[simp] lemma charge_deg {B : ℕ} (s : Multiset (Letter B)) :
    (charge s).deg = s.card := rfl

@[simp] lemma charge_zero (B : ℕ) : charge (0 : Multiset (Letter B)) = 0 := by
  apply Charge.ext <;> simp [charge]

lemma charge_add {B : ℕ} (s t : Multiset (Letter B)) :
    charge (s + t) = charge s + charge t := by
  apply Charge.ext <;> simp [charge]

/- Series depending on letter inputs. -/
abbrev Family (p : Setup) := ∀ τ : Input p, Series (Letter p.B) (Matrix p.C p.C τ.R)

variable {p : Setup}

/- Simultaneous guarantee for all coefficients up to degree `2*k`.
There is no requirement that `c` have positive degree. -/
def Packed (n : ℕ) (c : Charge) (f : Family p) : Prop :=
  ∀ s : Multiset (Letter p.B), s.card ≤ 2 * p.k →
    Rep n (c + charge s) (fun τ => coeff s (f τ))

namespace Packed

variable {c d : Charge} {n n' : ℕ} {f g : Family p}

lemma mono (hf : Packed n c f) (h : n ≤ n') : Packed n' c f :=
  fun _ hs => (hf _ hs).mono h

lemma const {x : Val p} (hx : Rep n c x) : Packed n c (fun τ => const (x τ)) := by
  intro s _
  by_cases hs : s = 0
  · simpa [hs]
  · simp only [coeff_const, ite_eq_right hs]
    exact Rep.zero

lemma one : Packed n 0 (1 : Family p) :=
  const Rep.one

lemma expo : Packed (p := p) 1 0 (fun τ => expo τ.T) := by
  have aux (l : List (Letter p.B)) :
      Rep (p := p) 1 (charge (l : Multiset (Letter p.B))) (fun τ => (l.map τ.T).prod) := by
    induction l with
    | nil =>
      simp only [Multiset.coe_nil, charge_zero, List.map_nil, List.prod_nil]
      exact Rep.one
    | cons a l ih =>
      rw [← Multiset.cons_coe, ← Multiset.singleton_add, charge_add]
      simp only [List.map_cons, List.prod_cons]
      apply Rep.mul _ ih
      simpa [charge] using Rep.letter (p := p) a
  intro s _
  simpa [coeff_expo] using aux s.toList

lemma sub (hf : Packed n c f) (hg : Packed n c g) (hc : 0 < c.deg) :
    Packed (n + 1) c (f - g) := by
  intro s hs
  simp only [Pi.sub_apply, map_sub]
  simp only [sub_eq_add_neg]
  exact Rep.add (by simp; omega) (hf s hs) (hg s hs).neg

lemma mul (hf : Packed n c f) (hg : Packed n d g) : Packed (n + 2) (c + d) (f * g) := by
  intro s hs
  by_cases h : s = 0
  · subst s
    simp only [Pi.mul_apply, coeff_mul_empty]
    apply Rep.mono (n := n) _ (by omega)
    simpa only [charge_zero, add_zero] using! (hf _ hs).mul (hg _ hs)
  have hpos : 0 < s.card := Multiset.card_pos.mpr h
  let pairs := s.antidiagonal
  have hcard : pairs.toFinset.card ≤ p.base :=
    calc
      _ ≤ (2 * p.k + 1) ^ Fintype.card (Letter p.B) := card_antidiagonal_le hs
      _ ≤ (2 * p.k + 1) ^ (2 * p.B + 4) :=
        Nat.pow_le_pow_right (by omega) (by rw [Letter.card]; omega)
      _ ≤ _ := le_max_right ..
  let term (ij : Multiset (Letter p.B) × Multiset (Letter p.B)) : Val p :=
    (fun τ => coeff ij.1 (f τ) * coeff ij.2 (g τ))
  have he : (fun τ => coeff s ((f * g) τ)) = ∑ ij ∈ pairs.toFinset, pairs.count ij • term ij := by
    funext τ
    rw [Pi.mul_apply, coeff_mul, Finset.sum_multiset_map_count, Finset.sum_apply]
    rfl
  rw [he]
  apply Rep.sum (by simp only [Charge.add_deg, charge_deg]; omega) hcard
  rintro ⟨i, j⟩ hij
  have hsum : i + j = s := Multiset.mem_antidiagonal.mp (Multiset.mem_toFinset.mp hij)
  apply Rep.nsmul
  · have hbound : i.card + j.card ≤ 2 * p.k := by rwa [← Multiset.card_add, hsum]
    rw [← hsum, charge_add, add_add_add_comm]
    exact (hf _ (by omega)).mul (hg _ (by omega))
  · calc
      _ ≤ pairs.card := Multiset.count_le_card _ _
      _ = 2 ^ s.card := Multiset.card_antidiagonal s
      _ ≤ p.base ^ (c + d + charge s).deg := by
        simp only [Charge.add_deg, charge_deg]
        have := p.base_ge
        gcongr <;> omega

lemma cut (hf : Packed n c f) (hc : 0 < c.deg) (side : Side) (u : ℝ) (offset : ℕ) :
    Packed (n + 1) c (fun τ => cut side p.t u offset (f τ)) := by
  intro s hs
  simp only [coeff_cut]
  exact (hf _ hs).masked (by simp; omega) _

/- Variant for correcting a factor. In positive degree this applies a mask and
negates; in degree zero it just returns the identity. -/
lemma correct (hf : Packed n 0 f) (h : ∀ τ, coeff 0 (f τ) = 1) (side : Side) (u : ℝ) :
    Packed (n + 1) 0 (fun τ => 1 - Window.cut side p.t u 0 (f τ - 1)) := by
  intro s hs
  by_cases hs0 : s = 0
  · simp [hs0, coeff_cut, h]
    exact Rep.one
  · simp only [map_sub, coeff_one, coeff_cut, ite_eq_right hs0, map_zero, sub_zero, zero_sub]
    exact ((hf _ hs).masked (by simp [Multiset.card_pos.mpr hs0]) _).neg

lemma newton (p : Setup) (u : ℝ) (n : ℕ) :
    Packed (7 * n + 1) 0 (fun τ => (iterate p.t u τ.T n).1) ∧
    Packed (7 * n + 1) 0 (fun τ => (iterate p.t u τ.T n).2) := by
  induction n with
  | zero => exact ⟨one, one⟩
  | succ n ih =>
    let x : Family p := fun τ => (iterate p.t u τ.T n).1
    let y : Family p := fun τ => (iterate p.t u τ.T n).2
    let sandwich : Family p := fun τ => x τ * Series.expo τ.T * y τ
    have he : Packed (7 * n + 5) 0 sandwich := by
      simpa only [add_zero] using!
        (ih.1.mul (expo.mono (by omega))).mul (ih.2.mono (by omega))
    have he0 (τ) : coeff 0 (sandwich τ) = 1 := by simp [sandwich, x, y, coeff_iterate_empty]
    rw [show 7 * (n + 1) + 1 = 7 * n + 5 + 1 + 2 from by omega]
    constructor
    · simpa only [add_zero] using! (he.correct he0 .fast u).mul (ih.1.mono (by omega))
    · have hy : Packed (7 * n + 5 + 1) 0 y := ih.2.mono (by omega)
      simpa only [add_zero] using! hy.mul (he.correct he0 .slow u)

/- Both inverse factors are computable within the bounds,
with `n` logarithmic in `k`. -/
lemma factors (hn : 2 * p.k < 2 ^ n) (u : ℝ) :
    Packed (7 * n + 1) 0 (fun τ => fast p.t u τ.T) ∧
    Packed (7 * n + 1) 0 (fun τ => slow p.t u τ.T) := by
  obtain ⟨hx, hy⟩ := newton p u n
  constructor
  · intro s hs
    simp_rw [← (coeff_iterate p.t u _ n s (hs.trans_lt hn)).1]
    exact hx s hs
  · intro s hs
    simp_rw [← (coeff_iterate p.t u _ n s (hs.trans_lt hn)).2]
    exact hy s hs

/- Insert a pad slot. The resulting charge includes the requirement for a pad
block of displacement at least `a` — the `insertWindow` formula makes that
restriction directly. -/
lemma insert (hn : 2 * p.k < 2 ^ n) (j : Fin p.B) :
    Packed (7 * n + 11) ⟨1, 0, 1, True⟩
      (fun τ => insertWindow p.t p.a p.b τ.T (.pad j)) := by
  let shift : Charge := ⟨1, 0, 1, True⟩
  let l : Val p := fun τ => mask (fun r s => p.a ≤ p.t r - p.t s) (τ.T (.pad j))
  let w : Family p := fun τ => window p.t p.a p.b τ.T
  have hpre (u : ℝ) : Packed (7 * n + 3) 0 (fun τ => fast p.t u τ.T * Series.expo τ.T) := by
    simpa only [add_zero] using! (factors hn u).1.mul (expo.mono (by omega))
  have hw : Packed (7 * n + 5) 0 w := by
    simpa only [add_zero] using! (hpre p.a).mul ((factors hn p.b).2.mono (by omega))
  have hm (u : ℝ) : Packed (7 * n + 8) shift (fun τ => mark p.t u τ.T (l τ)) := by
    have hl : Rep 1 shift l := Rep.masked_pad j
    have h := ((hpre u).mul ((const hl).mono (by omega))).mul
      ((factors hn u).2.mono (by omega))
    rw [add_zero, zero_add] at h
    exact h.cut Nat.zero_lt_one .fast u 1
  replace hw : Packed (7 * n + 8) 0 w := hw.mono (by omega)
  have h₁ := hw.mul (hm p.b)
  have h₂ := (hm p.a).mul hw
  rw [zero_add] at h₁
  rw [add_zero] at h₂
  exact h₁.sub h₂ Nat.zero_lt_one

end Packed

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Peel/Geometry.lean -/
section

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open OAI.NumberTheory.Transcendence.Tensor (Plane)

/- Propagation region `h` for free reading.
Here `u` is the support function of the polytope holding the letters. -/
structure PeelGeom (p : Params) (u : Plane → ℝ)
    {C : Type} (inside : C → Set Plane) (time : C → ℝ) (ends : Finset C)
    (h : Plane → ℝ) : Prop where
  nonneg (P) : 0 ≤ h P
  add (P Q) : h (P + Q) ≤ h P + h Q
  wall (P) : h P ≤ p.Z * ‖P‖
  letter (P) : h P ≤ u P
  read (i) : i ∈ ends → ∀ P ∈ inside i, P 0 ≤ h P
  /- If a move from `src` to `dst` permits displacement ≥ a on clocks,
  the move is covered by already-free knowledge of a pad. -/
  slow (src dst) (fast : p.a ≤ time dst - time src) (P Q : Plane) :
    P ∈ inside src → P + Q ∈ inside dst → h (P + Q) ≤ max (u Q) (p.V * Q 0)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Integer/Run.lean -/
section

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

variable {C L : Type} [Fintype C] {R R' : Type} [CommRing R] [CommRing R']

/- A split over cells `C`; all pieces satisfy their respective confinement condition. -/
structure IsSplit (hold : C → R → Prop) (x : R) (xs : C → R) : Prop where
  sum_eq : (∑ c, xs c) = x
  held : ∀ c, hold c (xs c)

theorem IsSplit.map {hold : C → R → Prop} {x : R} {xs : C → R}
    (hs : IsSplit hold x xs) (f : R →+* R')
    {hold' : C → R' → Prop} (hf : ∀ c x, hold c x → hold' c (f x)) :
    IsSplit hold' (f x) (fun c => f (xs c)) :=
  ⟨by rw [← map_sum, hs.sum_eq], fun c => hf c _ (hs.held c)⟩

variable [DecidableEq C]

/- Run of an `Expr` from input to output vector.
In the construction, `R` is center-indexed tuples of integers in the number field.
The `hold` predicate in each cell is availability on a polytope with large support off
the corresponding open cell. -/
inductive Run (hold : C → R → Prop) (letters : L → R) :
    Expr C L → (C → R) → (C → R) → Prop
  | diag (z : ℤ) (keep : C → Bool) (x : C → R) :
      Run hold letters (.diag z keep) x (fun c => (if keep c then z else 0) • x c)
  | block {dst src : C} {l : L} {x ys : C → R}
      (hs : IsSplit hold (letters l * x src) ys) :
      Run hold letters (.block dst src l) x (Pi.single dst (ys dst))
  | add {F G : Expr C L} {x y z : C → R}
      (hF : Run hold letters F x y) (hG : Run hold letters G x z) :
      Run hold letters (.add F G) x (y + z)
  | mul {F G : Expr C L} {x y z : C → R}
      (hF : Run hold letters F y z) (hG : Run hold letters G x y) :
      Run hold letters (.mul F G) x z

variable {hold : C → R → Prop} {letters : L → R} {e : Expr C L} {x y : C → R}

/- Map a run along any ring homomorphism preserving confinement. -/
theorem Run.map (h : Run hold letters e x y) (f : R →+* R')
    {hold' : C → R' → Prop} (hf : ∀ c z, hold c z → hold' c (f z)) :
    Run hold' (fun l => f (letters l)) e (fun c => f (x c)) (fun c => f (y c)) := by
  induction h with
  | diag z keep x =>
    simp only [map_zsmul]
    exact .diag ..
  | @block dst src l x ys hs =>
    have hmap := hs.map f hf
    rw [map_mul] at hmap
    have heq : (fun c => f ((Pi.single dst (ys dst) : C → R) c)) =
        Pi.single dst (f (ys dst)) := by
      ext c
      simp only [Pi.single_apply, apply_ite f, map_zero]
    rw [heq]
    exact .block (ys := fun c => f (ys c)) hmap
  | add _ _ ih jh =>
    simp only [Pi.add_apply, map_add]
    exact Run.add ih jh
  | mul _ _ ih jh =>
    exact .mul ih jh

/- Confinement is preserved provided each confinement condition defines an additive subgroup. -/
theorem Run.held (h : Run hold letters e x y) (hx : ∀ c, hold c (x c))
    (hz : ∀ c, hold c 0)
    (ha : ∀ c u v, hold c u → hold c v → hold c (u + v))
    (hm : ∀ c (n : ℤ) u, hold c u → hold c (n • u)) :
    ∀ c, hold c (y c) := by
  induction h with
  | diag => exact fun c => hm _ _ _ (hx c)
  | block hs =>
    intro c
    rw [Pi.single_apply]
    split
    · subst c
      exact hs.held _
    · exact hz _
  | add _ _ ih jh => exact fun c => ha _ _ _ (ih hx c) (jh hx c)
  | mul _ _ ih jh => exact ih (jh hx)

/- Single job trace: split the anchor, run the formula, sum over end cells. -/
def Trace (hold : C → R → Prop) (letters : L → R) (anchor : R)
    (e : Expr C L) (ends : Finset C) (r : R) : Prop :=
  ∃ x z, IsSplit hold anchor x ∧ Run hold letters e x z ∧ r = ∑ c ∈ ends, z c

theorem Trace.map {anchor : R} {ends : Finset C} {r : R}
    (h : Trace hold letters anchor e ends r) (f : R →+* R')
    {hold' : C → R' → Prop} (hf : ∀ c z, hold c z → hold' c (f z)) :
    Trace hold' (fun l => f (letters l)) (f anchor) e ends (f r) := by
  obtain ⟨_, _, hs, hr, rfl⟩ := h
  exact ⟨_, _, hs.map f hf, hr.map f hf, map_sum f _ _⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

end

end
