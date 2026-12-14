import Conjectures.Goldbach.OaiDec12B19Schanuel.Part087Support
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Projections
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part018Plurisubharmonic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part029Subfamily
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part033TailLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part034VolumeLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part037Gram
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part048SumTransfer
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part087Support
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part090System
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part097RecordBounds
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part102Sample
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part114Recovery
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part118Existence
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison.MatchingOperators
section

/-!
# Pairs of operators at two places

The archimedean and local operators compose and tensor componentwise. Bounded Laurent approximations determine admissibility.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison

open OAI.NumberTheory.Transcendence.Schanuel Filter Matrix
open OAI.NumberTheory.Transcendence.Schanuel.Calibration Presentation Circuit
open scoped Matrix.Norms.L2Operator

variable {p : Plan}

structure PairedOperator (f : SelectedScales p) (X : Rack) where
  arch (i : f.I) : (GateSystem.Gate (X.post p (f.n i)) (X.post p (f.n i)))
  loc (i : f.I) (b : ℕ) : GL (X (f.n i) b) ℂ

variable {f : SelectedScales p} {X Y : Rack}
namespace PairedOperator

lemma ext {g h : PairedOperator f X} (ha : g.arch = h.arch) (hl : g.loc = h.loc) : g = h := by
  cases g
  cases h
  congr

instance : One (PairedOperator f X) := ⟨⟨fun _ => idG, fun _ _ => 1⟩⟩
instance : Mul (PairedOperator f X) := ⟨fun g h =>
  ⟨fun i => (GateSystem.seq (h.arch i) (g.arch i)), fun i b => g.loc i b * h.loc i b⟩⟩
instance : Inv (PairedOperator f X) := ⟨fun g => ⟨fun i => invG (g.arch i), fun i b => (g.loc i b)⁻¹⟩⟩

@[simp] lemma arch_one (i) : (1 : PairedOperator f X).arch i = idG := rfl
@[simp] lemma arch_mul (g h : PairedOperator f X) (i) : (g*h).arch i = (GateSystem.seq (h.arch i) (g.arch i)) := rfl
@[simp] lemma arch_inv (g : PairedOperator f X) (i) : g⁻¹.arch i = invG (g.arch i) := rfl
@[simp] lemma loc_one (i b) : (1 : PairedOperator f X).loc i b = 1 := rfl
@[simp] lemma loc_mul (g h : PairedOperator f X) (i b) : (g*h).loc i b = g.loc i b * h.loc i b := rfl
@[simp] lemma loc_inv (g : PairedOperator f X) (i b) : g⁻¹.loc i b = (g.loc i b)⁻¹ := rfl

instance : Group (PairedOperator f X) where
  mul_one g := PairedOperator.ext (funext fun i => id_seq (g.arch i))
    (funext fun i => funext fun b => mul_one (g.loc i b))
  one_mul g := PairedOperator.ext (funext fun i => seq_id (g.arch i))
    (funext fun i => funext fun b => one_mul (g.loc i b))
  mul_assoc g h k := PairedOperator.ext
    (funext fun i => (Circuit.seq_assoc (k.arch i) (h.arch i) (g.arch i)).symm)
    (funext fun i => funext fun b => mul_assoc (g.loc i b) (h.loc i b) (k.loc i b))
  inv_mul_cancel g := PairedOperator.ext (funext fun i => self_seq_inv (g.arch i))
    (funext fun i => funext fun b => inv_mul_cancel (g.loc i b))

def par (g : PairedOperator f X) (h : PairedOperator f Y) : PairedOperator f (X.prod Y) where
  arch i := (GateSystem.par (g.arch i) (h.arch i))
  loc i b := (g.loc i b).kronecker (h.loc i b)

@[simp] lemma arch_par (g : PairedOperator f X) (h : PairedOperator f Y) (i) :
    (g.par h).arch i = (GateSystem.par (g.arch i) (h.arch i)) := rfl

@[simp] lemma loc_par (g : PairedOperator f X) (h : PairedOperator f Y) (i b) :
    (g.par h).loc i b = (g.loc i b).kronecker (h.loc i b) := rfl

lemma par_one_one : (1 : PairedOperator f X).par (1 : PairedOperator f Y) = 1 :=
  PairedOperator.ext (funext fun i => par_id_id (A := X.post p (f.n i)) (B := Y.post p (f.n i)))
    (funext fun _ => funext fun _ => Units.ext one_kronecker_one)

lemma par_mul_par (g : PairedOperator f X) (h : PairedOperator f Y) (g' : PairedOperator f X) (h' : PairedOperator f Y) :
    g.par h * g'.par h' = (g*g').par (h*h') :=
  PairedOperator.ext (funext fun i => par_seq_par (g'.arch i) (h'.arch i) (g.arch i) (h.arch i))
    (funext fun _ => funext fun _ => Units.ext (mul_kronecker_mul ..).symm)

lemma inv_par (g : PairedOperator f X) (h : PairedOperator f Y) :
    (g.par h)⁻¹ = g⁻¹.par h⁻¹ :=
  PairedOperator.ext (funext fun i => invG_par (g.arch i) (h.arch i)) rfl

abbrev Routing (f : SelectedScales p) (X : Rack) :=
  ∀ i b, Equiv.Perm (X (f.n i) b)

def perm (f : SelectedScales p) (X : Rack) (e : Routing f X) : PairedOperator f X where
  arch i := MatrixIso.perm (e i)
  loc i b := ⟨(e i b).pmat ℂ, (e i b).symm.pmat ℂ,
    (e i b).pmat_mul_symm, (e i b).pmat_symm_mul⟩

@[simp] lemma arch_perm (e : Routing f X) (i) : (perm f X e).arch i = MatrixIso.perm (e i) := rfl

@[simp] lemma loc_perm_val (e : Routing f X) (i b) :
    ((perm f X e).loc i b).val = (e i b).pmat ℂ := rfl

lemma inv_perm (e : Routing f X) : (perm f X e)⁻¹ = perm f X (fun i b => (e i b).symm) := rfl

def EventuallyEqLocal (g h : PairedOperator f X) : Prop :=
  ∀ᶠ i in f.V, ∀ᶠ b in cloud, g.loc i b = h.loc i b

def Bounded (g : PairedOperator f X) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in f.V, ∀ᶠ b in cloud,
    ‖(g.arch i).mat b‖ ≤ Real.exp (C / p.t (f.n i) b) ∧
    ‖(g.arch i).back b‖ ≤ Real.exp (C / p.t (f.n i) b)

namespace Bounded

lemma one : Bounded (1 : PairedOperator f X) :=
  ⟨0, .of_forall fun _ => .of_forall fun _ => by
    rw [zero_div, Real.exp_zero]
    exact ⟨l2_opNorm_one_le, l2_opNorm_one_le⟩⟩

lemma perm (e : Routing f X) : Bounded (perm f X e) :=
  ⟨0, .of_forall fun _ => .of_forall fun _ => by
    rw [zero_div, Real.exp_zero]
    exact ⟨Equiv.norm_pmat_le _, Equiv.norm_pmat_le _⟩⟩

lemma inv {g : PairedOperator f X} (hg : g.Bounded) : g⁻¹.Bounded :=
  hg.imp fun _ h => h.mono fun _ hi => hi.mono fun _ hb => hb.symm

lemma mul {g h : PairedOperator f X} (hg : g.Bounded) (hh : h.Bounded) : (g*h).Bounded := by
  obtain ⟨C,hg⟩ := hg
  obtain ⟨D,hh⟩ := hh
  refine ⟨C+D, ?_⟩
  filter_upwards [hg,hh] with i hg hh
  filter_upwards [hg,hh] with b hg hh
  rw [add_div, Real.exp_add]
  constructor
  · exact (norm_mul_le _ _).trans (mul_le_mul hg.1 hh.1 (norm_nonneg _) (Real.exp_pos _).le)
  · rw [mul_comm]
    exact (norm_mul_le _ _).trans (mul_le_mul hh.2 hg.2 (norm_nonneg _) (Real.exp_pos _).le)

lemma par {g : PairedOperator f X} {h : PairedOperator f Y}
    (hg : g.Bounded) (hh : h.Bounded) : (g.par h).Bounded := by
  obtain ⟨C,hg⟩ := hg
  obtain ⟨D,hh⟩ := hh
  refine ⟨C+D, ?_⟩
  filter_upwards [hg,hh] with i hg hh
  filter_upwards [hg,hh] with b hg hh
  rw [add_div, Real.exp_add]
  exact ⟨(l2_opNorm_kronecker_le ..).trans
    (mul_le_mul hg.1 hh.1 (norm_nonneg _) (Real.exp_pos _).le),
    (l2_opNorm_kronecker_le ..).trans (mul_le_mul hg.2 hh.2 (norm_nonneg _) (Real.exp_pos _).le)⟩

end Bounded
end PairedOperator

/-- Allowed subgroup, compatible with parallel product. -/
structure Scope (f : SelectedScales p) where
  ok {X : Rack} : PairedOperator f X → Prop
  one {X : Rack} : ok (X := X) 1
  mul {X : Rack} {g h : PairedOperator f X} : ok g → ok h → ok (g*h)
  inv {X : Rack} {g : PairedOperator f X} : ok g → ok g⁻¹
  par {X Y : Rack} {g : PairedOperator f X} {h : PairedOperator f Y} : ok g → ok h → ok (g.par h)
  bounded {X : Rack} {g : PairedOperator f X} : ok g → g.Bounded

structure OperatorAdmissibility (f : SelectedScales p) where
  /-- Commands admitting common comparison. -/
  same : Scope f
  /-- Commands admitting arc comparison. -/
  arc : Scope f
  incl {X : Rack} {g : PairedOperator f X} : same.ok g → arc.ok g

end OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison

end
end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison.Reflection
section

/-!
# Nonarchimedean distance comparison

A CAT(0) realization gives one-sided bounds for admissible operators and an exact limit for operators satisfying the stronger cost condition.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison

open OAI.NumberTheory.Transcendence.Schanuel Filter Topology
open OAI.NumberTheory.Transcendence.Schanuel.Calibration Presentation Circuit Pairing

variable {p : Plan} {f : SelectedScales p}

universe v

/-- A p-side metric realization, compared with a specified family `D` of distance
profiles on command-applied operands.

`pt` has to be defined everywhere, but its values off the allowed family don't
matter.
-/
structure Reflection (P : OperatorAdmissibility f) (X : Rack) (A : Type*) (good : A → Prop)
    (D : PairedOperator f X → A → PairedOperator f X → A → f.I → ℝ) where
  Y : Type v
  [metric : MetricSpace Y]
  [cat : CAT.Space Y]
  pt : PairedOperator f X → A → Y
  contract {g h} {x y} : P.arc.ok g → P.arc.ok h → good x → good y →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in f.V, dist (pt g x) (pt h y) ≤ D g x h y i + ε
  detect {g h} {x y} : P.same.ok g → P.same.ok h → good x → good y →
    Tendsto (D g x h y) f.V (𝓝 (dist (pt g x) (pt h y)))
  equivariant {g h g' h'} {x y} :
    P.arc.ok g → P.arc.ok h → P.arc.ok g' → P.arc.ok h' → good x → good y →
    (g⁻¹ * h).EventuallyEqLocal (g'⁻¹ * h') →
    dist (pt g x) (pt h y) = dist (pt g' x) (pt h' y)

instance fieldbpd63p0 : OAI.projectionType (@Reflection.metric) := @Reflection.metric
instance fieldbpd63p1 : OAI.projectionType (@Reflection.cat) := @Reflection.cat

variable {X : Rack}

namespace Reflection

variable {A : Type*} {P : OperatorAdmissibility f} {good : A → Prop} {D}
  (R : Reflection.{v} P X A good D)

lemma dist_le {g h} {x y} (hg : P.arc.ok g) (hh : P.arc.ok h)
    (hx : good x) (hy : good y)
    {b} (lim : Tendsto (D g x h y) f.V (𝓝 b)) :
    dist (R.pt g x) (R.pt h y) ≤ b :=
  le_of_forall_pos_le_add fun ε pos =>
    ge_of_tendsto (lim.add_const ε) (R.contract hg hh hx hy ε pos)

lemma dist_mul {c g h} {x y} (hc : P.arc.ok c) (hg : P.arc.ok g) (hh : P.arc.ok h)
    (hx : good x) (hy : good y) :
    dist (R.pt (c*g) x) (R.pt (c*h) y) = dist (R.pt g x) (R.pt h y) := by
  apply R.equivariant (P.arc.mul hc hg) (P.arc.mul hc hh) hg hh hx hy
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  exact .of_forall fun _ => .of_forall fun _ => rfl

lemma sameLoc {g h} {x} (hg : P.arc.ok g) (hh : P.arc.ok h)
    (hx : good x) (e : g.EventuallyEqLocal h) :
    R.pt g x = R.pt h x := by
  rw [← dist_eq_zero, R.equivariant hg hh hh hh hx hx, dist_self]
  exact e.mono fun _ hi => hi.mono fun _ hb => by simp only [PairedOperator.loc_mul, PairedOperator.loc_inv, hb]

end Reflection

variable {w : Waist p} {E : StateFamily f}

def scene (s : p.P) (θ : f.I → Phases) (g : PairedOperator f X) (x : Family f E X)
    (h : PairedOperator f X) (y : Family f E X) (i : f.I) : ℝ :=
  dist (run (g.arch i) (x i s (θ i))) (run (h.arch i) (y i s (θ i)))

abbrev AdmissibleDistanceComparison (P : OperatorAdmissibility f) (H : ClosedPairs f w E) (s : p.P) (θ : f.I → Phases) (X : Rack) :=
  Reflection.{1} P X (Family f E X) (H.admissiblePair X) (scene s θ)

/-- Bounded displacement at cold for bounded commands. -/
def Controlled (E : StateFamily f) : Prop :=
  ∀ {X : Rack} {g : PairedOperator f X}, g.Bounded → ∃ C, ∀ᶠ i in f.V, ∀ s,
    dist (run (g.arch i) (StateLimit.cold (E i s) _)) (StateLimit.cold (E i s) _) ≤ C

structure DistanceComparison (P : OperatorAdmissibility f) (H : ClosedPairs f w E) (s : p.P) (θ : f.I → Phases) :
    Prop where
  controlled : Controlled E
  foil : ∀ (X : Rack), p.Sized X → Nonempty (AdmissibleDistanceComparison P H s θ X)

lemma Controlled.bdd (h : Controlled E)
    {H : ClosedPairs f w E} {x : Family f E X} (hx : H.admissiblePair X x)
    {g : PairedOperator f X} (hg : g.Bounded) :
    ∃ C, ∀ᶠ i in f.V, ∀ s t, dist (run (g.arch i) (x i s t)) (StateLimit.cold (E i s) _) ≤ C := by
  obtain ⟨a,hx⟩ := H.bounded hx
  obtain ⟨b,hg⟩ := h hg
  refine ⟨a+b, (hx.and hg).mono fun i hi s t => ?_⟩
  refine (dist_triangle ..).trans (add_le_add ?_ (hi.2 s))
  exact (dist_run ..).trans_le (hi.1 s t)

end OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison

end
end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison.ExpressionReflection
section

/-!
# Distance comparison for arithmetic expressions

Comparison on polynomial expressions supplies the distance profiles used to extend the result to admissible states.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison

open OAI.NumberTheory.Transcendence.Schanuel
open OAI.NumberTheory.Transcendence.Schanuel.Calibration Presentation Circuit Pairing

variable {p : Plan} {f : SelectedScales p}

def expressionDistance [Sound] [HasCellAction] {w : Waist p} (s : p.P) (θ : f.I → Phases) {X : Rack}
    (g : PairedOperator f X) (x : Expr f w X)
    (h : PairedOperator f X) (y : Expr f w X) (i : f.I) : ℝ :=
  dist (run (g.arch i) (x.sample i s (θ i))) (run (h.arch i) (y.sample i s (θ i)))

abbrev ExpressionReflection [Sound] [HasCellAction] (P : OperatorAdmissibility f) (w : Waist p) (s : p.P) (θ : f.I → Phases)
    (X : Rack) :=
  Reflection.{1} P X (Expr f w X) (fun _ => True) (expressionDistance s θ)

def ExpressionDistanceComparison (P : OperatorAdmissibility f) (w : Waist p) (s : p.P) (θ : f.I → Phases) : Prop :=
  ∀ [Sound] [HasCellAction], ∀ X, p.Sized X → Nonempty (ExpressionReflection P w s θ X)

end OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison

end
end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison.ReflectionPrinciple
section

/-!
# Existence of a distance comparison

Admissible pairs and calibration data yield a comparison once the expression-level comparison is available.
-/

section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison

open OAI.NumberTheory.Transcendence.Schanuel
open OAI.NumberTheory.Transcendence.Schanuel.Calibration Pairing

class DistanceComparisonExistence : Prop where
  exists_comparison : ∀ {p : Plan} (f : SelectedScales p), f.Focus → (∀ i s, GHZ.Ready (f.env i s)) →
    ∃ E : StateFamily f,
      (∀ i s, Nonempty (E i s).Kit) ∧
      ∀ w : Waist p, ∃ H : ClosedPairs f w E,
        ∀ (P : OperatorAdmissibility f) (s : p.P) (θ : f.I → Phases),
          ExpressionDistanceComparison P w s θ → DistanceComparison P H s θ

end OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison.OperatorReflection
section

/-!
# Extending distance comparison to admissible states

Dyadic pairing synchronizes finitely many admissible states and extends the comparison from polynomial expressions.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison

open OAI.NumberTheory.Transcendence.Schanuel Filter Topology
open OAI.NumberTheory.Transcendence.Schanuel.Calibration Presentation Circuit Pairing

variable {p : Plan} {f : SelectedScales p} {P : OperatorAdmissibility f}
variable {X : Rack} {A : Type 1} {good : A → Prop}
  {D : PairedOperator f X → A → PairedOperator f X → A → f.I → ℝ}

private def Match (faithful : Prop) (ε d d' : ℝ) : Prop :=
  d' ≤ d + ε ∧ (faithful → d ≤ d' + ε)

/-- Partial interpretation sufficient for reflecting a finite list: distance comparison
is required if both operands belong to the list (but with *arbitrary* allowed
commands), to a specified tolerance. Equivariance holds throughout. -/
private structure Patch (P : OperatorAdmissibility f) (X : Rack) (A : Type 1) (good : A → Prop)
    (D : PairedOperator f X → A → PairedOperator f X → A → f.I → ℝ)
    (s : Finset A) (ε : ℝ) where
  Y : Type 1
  [metric : MetricSpace Y]
  [cat : CAT.Space Y]
  pt : PairedOperator f X → A → Y
  cmp {g h x y} : P.arc.ok g → P.arc.ok h → good x → good y → x ∈ s → y ∈ s →
    ∀ᶠ i in f.V, Match (P.same.ok g ∧ P.same.ok h) ε (D g x h y i) (dist (pt g x) (pt h y))
  equiv {g h g' h' x y} :
    P.arc.ok g → P.arc.ok h → P.arc.ok g' → P.arc.ok h' →
    (g⁻¹ * h).EventuallyEqLocal (g'⁻¹ * h') →
    dist (pt g x) (pt h y) = dist (pt g' x) (pt h' y)

local instance fieldbpd129p0 : OAI.projectionType (@Patch.metric) := @Patch.metric
local instance fieldbpd129p1 : OAI.projectionType (@Patch.cat) := @Patch.cat

private lemma of_patch {o : A} (ho : good o)
    (bdd : ∀ g x, P.arc.ok g → good x → ∃ B, ∀ᶠ i in f.V, D g x 1 o i ≤ B)
    (patch : ∀ s ε, 0 < ε → Nonempty (Patch P X A good D s ε)) :
    Nonempty (Reflection.{1} P X A good D) := by
  classical
  let I := Finset A × ℕ
  let U := Ultrafilter.of (atTop (α := I))
  let r (i : I) : ℝ := 1 / (i.2 + 1 : ℝ)
  let R (i : I) := (patch i.1 (r i) (by unfold r; positivity)).some
  let go g x i := (R i).pt g x
  have big (s : Finset A) {ε : ℝ} (he : 0 < ε) :
      ∀ᶠ i in U, s ⊆ i.1 ∧ r i ≤ ε := by
    obtain ⟨n,hn⟩ := eventually_atTop.mp (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (ge_mem_nhds he))
    exact Ultrafilter.of_le _ ((eventually_ge_atTop (s,n)).mono fun _ hi => ⟨hi.1,hn _ hi.2⟩)
  have limits (g x) : ∃ y : CAT.UL U (go 1 o),
      P.arc.ok g → good x → CAT.UL.Lim (go g x) y := by
    by_cases h : P.arc.ok g ∧ good x
    · obtain ⟨B,hB⟩ := bdd g x h.1 h.2
      have near : CAT.UL.Near U (go g x) (go 1 o) := by
        refine ⟨B+1, (big {x,o} zero_lt_one).mono fun i hi => ?_⟩
        obtain ⟨_,b,c⟩ := (hB.and ((R i).cmp h.1 P.arc.one h.2 ho
          (hi.1 (by simp)) (hi.1 (by simp)))).exists
        exact c.1.trans (add_le_add b hi.2)
      exact ⟨_, fun _ _ => near.lim_pt⟩
    · exact ⟨CAT.UL.base _ _, fun hg hx => False.elim (h ⟨hg,hx⟩)⟩
  choose pt lim using limits
  have cmp {g h x y} (hg : P.arc.ok g) (hh : P.arc.ok h) (hx : good x) (hy : good y)
      {ε : ℝ} (he : 0 < ε) :
      ∀ᶠ i in f.V, Match (P.same.ok g ∧ P.same.ok h) ε
        (D g x h y i) (dist (pt g x) (pt h y)) := by
    obtain ⟨j, ⟨s,b⟩,c⟩ := ((big {x,y} (half_pos he)).and
      (((lim _ _ hg hx).dist (lim _ _ hh hy)).eventually
        (Metric.closedBall_mem_nhds _ (half_pos he)))).exists
    apply ((R j).cmp hg hh hx hy (s (by simp)) (s (by simp))).mono
    intro i h
    rw [Real.dist_eq, abs_le] at c
    unfold go at c
    exact ⟨by linarith only [h.1,c.1,b], fun k => by linarith only [h.2 k,c.2,b]⟩
  exact ⟨{
    Y := CAT.UL U (go 1 o)
    pt := pt
    contract := fun hg hh hx hy _ he => (cmp hg hh hx hy he).mono fun _ hi => hi.1
    detect := fun hg hh hx hy => Metric.tendsto_nhds.mpr fun ε he =>
      (cmp (P.incl hg) (P.incl hh) hx hy (half_pos he)).mono fun _ hi => by
        rw [Real.dist_eq, abs_lt]; constructor
        · linarith only [hi.1,he]
        · linarith only [hi.2 ⟨hg,hh⟩,he]
    equivariant := fun hg hh hk hl hx hy e =>
      tendsto_nhds_unique ((lim _ _ hg hx).dist (lim _ _ hh hy))
        (((lim _ _ hk hx).dist (lim _ _ hl hy)).congr fun i => ((R i).equiv hg hh hk hl e).symm)
  }⟩

variable {w : Waist p} {E : StateFamily f}

/-- Finite synchronization of cold pads. -/
private lemma pads {C : PairClass f w E} (sz : p.Sized X) {δ : ℝ} (hd : 0 < δ)
    (s : Finset (Family f E X)) :
    ∃ Y : Rack, p.Sized Y ∧ ∀ x ∈ s, C.Pairs X x → C.Thick δ (x.pack (.cold f E Y)) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨X,sz,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨Y,hy,t⟩ := ih
    by_cases h : C.Pairs X x
    · obtain ⟨Z,hz⟩ := h δ hd
      refine ⟨Y.prod Z, hy.prod hz.sized.snd, fun y m p => ?_⟩
      rw [← Family.pack_cold]
      rcases Finset.mem_insert.mp m with rfl|m
      · exact (hz.pad hy).assoc.tailSwap
      · exact ((t y m p).pad hz.sized.snd).assoc
    · refine ⟨Y,hy, fun y m p => ?_⟩
      rcases Finset.mem_insert.mp m with rfl|m
      · exact False.elim (h p)
      · exact t _ m p

variable [Sound] [HasCellAction] [Stabilize.{1,1}] [Disk.HasSystem] [HasInterchange]
variable {s : p.P} {θ : f.I → Phases} (e : Seats f E) (hf : f.Focus)

private lemma patch (proc : ExpressionDistanceComparison P w s θ) (sz : p.Sized X)
    (l : Finset (Family f E X)) (ε : ℝ) (he : 0 < ε) :
    Nonempty (Patch P X (Family f E X) ((exprPairs e w hf).Pairs X) (scene s θ) l ε) := by
  classical
  let δ := ε/3
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨Y,sy,t⟩ := pads (C := exprPairs e w hf) sz (half_pos hd) l
  have sources (x) : ∃ u : Expr f w (X.prod Y),
      x ∈ l → (exprPairs e w hf).Pairs X x → Shadow e u δ (x.pack (.cold f E Y)) := by
    by_cases h : x ∈ l ∧ (exprPairs e w hf).Pairs X x
    · obtain ⟨u,k⟩ := (t x h.1 h.2).shadow hd
      exact ⟨u, fun _ _ => k⟩
    · exact ⟨.base .., fun a b => False.elim (h ⟨a,b⟩)⟩
  choose u near using sources
  obtain ⟨R⟩ := proc _ (sz.prod sy)
  let pad (g : PairedOperator f X) := g.par (1 : PairedOperator f Y)
  have ok {g} (h : P.arc.ok g) : P.arc.ok (pad g) := P.arc.par h P.arc.one
  have cheap {g} (h : P.same.ok g) : P.same.ok (pad g) := P.same.par h P.same.one
  refine ⟨{
    Y := R.Y
    pt := fun g x => R.pt (pad g) (u x)
    equiv := fun hg hh hk hl h => R.equivariant
      (ok hg) (ok hh) (ok hk) (ok hl) trivial trivial (by
        simp only [pad, PairedOperator.inv_par, PairedOperator.par_mul_par]
        exact h.mono fun _ hi => hi.mono fun _ hb => by simp only [PairedOperator.loc_par,hb])
    cmp := ?_
  }⟩
  intro g h x y hg hh hx hy mx my
  let cap := expressionDistance s θ (pad g) (u x) (pad h) (u y)
  let d := dist (R.pt (pad g) (u x)) (R.pt (pad h) (u y))
  have r : ∀ᶠ i in f.V, Match (P.same.ok g ∧ P.same.ok h) δ (cap i) d := by
    have a : ∀ᶠ i in f.V, d ≤ cap i + δ := R.contract (ok hg) (ok hh) trivial trivial δ hd
    by_cases k : P.same.ok g ∧ P.same.ok h
    · have b : Tendsto cap f.V (𝓝 d) := R.detect (cheap k.1) (cheap k.2) trivial trivial
      exact (a.and (b.eventually (ge_mem_nhds (lt_add_of_pos_right _ hd)))).mono fun _ hi =>
        ⟨hi.1, fun _ => hi.2⟩
    · exact a.mono fun _ hi => ⟨hi, fun z => False.elim (k z)⟩
  filter_upwards [near _ mx hx, near _ my hy, r] with i a b k
  have c : dist (scene s θ g x h y i) (cap i) ≤ δ+δ := by
    have z := ((a s (θ i)).run ((pad g).arch i)).compare
      ((b s (θ i)).run ((pad h).arch i))
    rw [← Stable.pure_run, ← Stable.pure_run, Stable.dist_pure] at z
    simp only [pad, PairedOperator.arch_par, Family.pack] at z
    rw [run_par, run_par, dist_pack_right] at z
    exact z
  change Match _ ε _ d
  rw [Real.dist_eq, abs_le] at c
  have td : δ+δ+δ = ε := by unfold δ; ring
  exact ⟨by linarith only [k.1,c.1,td], fun j => by linarith only [k.2 j,c.2,td]⟩

include e
omit [HasInterchange] in
private lemma controlled : Controlled E := by
  intro X g hg
  obtain ⟨C,k⟩ := hg
  refine ⟨C, k.mono fun i hi s => ?_⟩
  exact (((e i s).on_cold _).run (g.arch i)).left_le ((e i s).on_cold _) |>.trans (by
    rw [add_zero, zero_add, ← Stable.pure_basePt, ← Stable.pure_run, Stable.dist_pure]
    apply ShiftedLattice.Strip.dist_le
    apply MatrixIso.strip_base
    · exact fun _ he => hi.mono fun b hb => hb.1.trans <| Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right he.le) (p.t_pos _ b).le)
    · exact fun _ he => hi.mono fun b hb => hb.2.trans <| Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right he.le) (p.t_pos _ b).le))

lemma of_dyadic_pairs (b : (exprPairs e w hf).PairsDyadic) (proc : ExpressionDistanceComparison P w s θ) :
    DistanceComparison P ((exprPairs e w hf).closePairs b) s θ where
  controlled := controlled e
  foil Z sz := by
    let H := (exprPairs e w hf).closePairs b
    refine of_patch (H.cold sz) ?_ (patch e hf proc sz)
    intro g x hg hx
    obtain ⟨C,k⟩ := Controlled.bdd (H := H) (controlled e) hx (P.arc.bounded hg)
    exact ⟨C, k.mono fun i hi => by rw [scene, PairedOperator.arch_one, run_id]; exact hi s _⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison.ReflectionProof
section

/-!
# Constructing the distance comparison

The calibration of complex Schanuel supplies the thermal systems and dyadic pairing used to extend the expression-level comparison.
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison

open OAI.NumberTheory.Transcendence.Schanuel
open Presentation Circuit Pairing GHZ

theorem DistanceComparisonExistence.of_dyadic_pairing
    [Sound] [HasCellAction] [Stabilize.{1,1}] [Disk.HasSystem] [HasInterchange] (mp : ExteriorCost.MidpointBound) :
    DistanceComparisonExistence where
  exists_comparison f hf r := by
    let T : ∀ i s, PlaceSystem (f.env i s) := fun i s =>
      Classical.choice (show Nonempty _ from r i s)
    refine ⟨canonical f T, fun i s => OAI.NumberTheory.Transcendence.Schanuel.Calibration.CalibrationExists.equipped mp (T i s), fun w => ?_⟩
    exact ⟨_, fun _ _ _ => of_dyadic_pairs (seats T) hf (pairsDyadic T w hf)⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison

end
