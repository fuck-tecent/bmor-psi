import Conjectures.Goldbach.OaiDec12B19Schanuel.Part048SumTransfer
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part009FinitePlace
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part015ReflectionProof
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part063CouplingStatement
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part065ScalarGenerators

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison.AsymptoticModel
section

/-!
# Uniform height bounds and vanishing differences

Two ultrafilters control scaled logarithmic heights. A model has bounded scaled height and a vanishing difference from the family being modeled.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison
open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.Calibration Filter
open scoped Kronecker

variable {p : Plan}

structure HeightScale (f : SelectedScales p) where
  site : Places.Place
  tf : ℕ → ℕ → ℝ
  tf_pos : ∀ n b, 0 < tf n b
  low : ∀ n, ∀ᶠ b in cloud, site.a ≤ 1 / tf n b

def HeightScale.arch (f : SelectedScales p) : HeightScale f where
  site := .arch 1
  tf := p.t
  tf_pos := p.t_pos
  low n := by
    filter_upwards [(p.t_small n).eventually (ge_mem_nhds zero_lt_one)] with b hb
    rw [Places.Place.a_arch, le_div_iff₀ (p.t_pos n b), one_mul]
    exact hb

abbrev OperatorFamily (f : SelectedScales p) (X : Rack) :=
  ∀ (i : f.I) (b : ℕ), Matrix (X (f.n i) b) (X (f.n i) b) ℂ

variable {f : SelectedScales p} {X Y : Rack}

def OperatorFamily.par (A : OperatorFamily f X) (B : OperatorFamily f Y) : OperatorFamily f (X.prod Y) :=
  fun i b => A i b ⊗ₖ B i b

namespace HeightScale

variable (e : HeightScale f)

def Bound (c : ℝ) (A : OperatorFamily f X) : Prop :=
  ∀ᶠ i in f.V, ∀ᶠ b in cloud, MatrixHeight.LocalBound e.site (c / e.tf (f.n i) b) (A i b)

def Mild (A : OperatorFamily f X) : Prop :=
  ∃ c, e.Bound c A

def Tiny (A : OperatorFamily f X) : Prop :=
  ∀ c, e.Bound c A

structure Models (A B : OperatorFamily f X) : Prop where
  mild : e.Mild B
  tiny : e.Tiny (A - B)

variable {e} {c c' : ℝ} {A B : OperatorFamily f X}

lemma Bound.zero : e.Bound c (0 : OperatorFamily f X) :=
  .of_forall fun _ => .of_forall fun _ => .zero

lemma Bound.one : e.Bound 0 (1 : OperatorFamily f X) :=
  .of_forall fun _ => .of_forall fun _ => by rw [zero_div]; exact .one

lemma Bound.relax (h : e.Bound c A) (le : c ≤ c') :
    e.Bound c' A :=
  h.mono fun _ hi => hi.mono fun _ hb =>
    hb.mono (div_le_div_of_nonneg_right le (e.tf_pos ..).le)

lemma Bound.neg (h : e.Bound c A) : e.Bound c (-A) :=
  h.mono fun _ hi => hi.mono fun _ hb => hb.neg

lemma Bound.add (h : e.Bound c A) (k : e.Bound c B) :
    e.Bound (1+c) (A+B) := by
  filter_upwards [h,k] with i hi ki
  filter_upwards [hi,ki,e.low (f.n i)] with b hb kb lb
  rw [add_div]
  exact (hb.add kb).mono (add_le_add_left lb _)

lemma Bound.mul (h : e.Bound c A) (k : e.Bound c' B) :
    e.Bound (c+c') (A*B) := by
  filter_upwards [h,k] with i hi ki
  filter_upwards [hi,ki] with b hb kb
  rw [add_div]
  exact hb.mul kb

lemma Bound.par {B : OperatorFamily f Y} (h : e.Bound c A) (k : e.Bound c' B) :
    e.Bound (c+c') (A.par B) := by
  filter_upwards [h,k] with i hi ki
  filter_upwards [hi,ki] with b hb kb
  rw [add_div]
  exact hb.kronecker kb

lemma Mild.zero : e.Mild (0 : OperatorFamily f X) := ⟨0,.zero⟩
lemma Mild.one : e.Mild (1 : OperatorFamily f X) := ⟨_,.one⟩

lemma Mild.add (h : e.Mild A) (k : e.Mild B) : e.Mild (A+B) :=
  let ⟨c,h⟩ := h
  let ⟨d,k⟩ := k
  ⟨_, (h.relax (le_max_left c d)).add (k.relax (le_max_right ..))⟩

lemma Mild.mul (h : e.Mild A) (k : e.Mild B) : e.Mild (A*B) :=
  ⟨_, h.choose_spec.mul k.choose_spec⟩

lemma Mild.par {B : OperatorFamily f Y} (h : e.Mild A) (k : e.Mild B) :
    e.Mild (A.par B) :=
  ⟨_, h.choose_spec.par k.choose_spec⟩

lemma Tiny.zero : e.Tiny (0 : OperatorFamily f X) := fun _ => .zero
lemma Tiny.mild (h : e.Tiny A) : e.Mild A := ⟨0, h _⟩

lemma Tiny.neg (h : e.Tiny A) : e.Tiny (-A) := fun c => (h c).neg

lemma Tiny.add (h : e.Tiny A) (k : e.Tiny B) : e.Tiny (A+B) := by
  intro c
  simpa using (h (-1+c)).add (k _)

lemma Tiny.mul (h : e.Tiny A) (k : e.Mild B) : e.Tiny (A*B) := by
  obtain ⟨d,k⟩ := k
  intro c
  simpa using (h (c-d)).mul k

lemma Mild.mul_tiny (h : e.Mild A) (k : e.Tiny B) : e.Tiny (A*B) := by
  obtain ⟨c,h⟩ := h
  intro d
  simpa using h.mul (k (-c+d))

lemma Tiny.par {B : OperatorFamily f Y} (h : e.Tiny A) (k : e.Mild B) :
    e.Tiny (A.par B) := by
  obtain ⟨d,k⟩ := k
  intro c
  simpa using (h (c-d)).par k

lemma Mild.par_tiny {B : OperatorFamily f Y} (h : e.Mild A) (k : e.Tiny B) :
    e.Tiny (A.par B) := by
  obtain ⟨c,h⟩ := h
  intro d
  simpa using h.par (k (-c+d))

lemma Mild.models (h : e.Mild A) : e.Models A A :=
  ⟨h, by rw [sub_self]; exact .zero⟩

lemma Models.one : e.Models (1 : OperatorFamily f X) 1 :=
  Mild.one.models

lemma Models.left (h : e.Models A B) : e.Mild A := by
  simpa using h.tiny.mild.add h.mild

lemma Models.symm (h : e.Models A B) : e.Models B A :=
  ⟨h.left, by simpa using h.tiny.neg⟩

lemma Models.trans {C : OperatorFamily f X} (h : e.Models A B) (k : e.Models B C) :
    e.Models A C :=
  ⟨k.mild, by simpa using h.tiny.add k.tiny⟩

lemma Models.mul {A' B' : OperatorFamily f X} (h : e.Models A B) (k : e.Models A' B') :
    e.Models (A * A') (B * B') :=
  ⟨h.mild.mul k.mild, by
    simpa only [sub_mul, mul_sub, sub_add_sub_cancel]
      using (h.tiny.mul k.left).add (h.mild.mul_tiny k.tiny)⟩

lemma Models.par {A' B' : OperatorFamily f Y} (h : e.Models A B) (k : e.Models A' B') :
    e.Models (A.par A') (B.par B') := by
  refine ⟨h.mild.par k.mild, ?_⟩
  have : A.par A' - B.par B' = (A-B).par A' + B.par (A'-B') := by
    ext
    simp [OperatorFamily.par, sub_mul, mul_sub]
  rw [this]
  exact (h.tiny.par k.left).add (h.mild.par_tiny k.tiny)

lemma Tiny.of_zero (h : ∀ᶠ i in f.V, ∀ᶠ b in cloud, A i b = 0) :
    e.Tiny A :=
  fun _ => h.mono fun _ hi => hi.mono fun _ hb => by rw [hb]; exact .zero

lemma Mild.models_of_eq (h : e.Mild B) (eq : ∀ᶠ i in f.V, ∀ᶠ b in cloud, A i b = B i b) :
    e.Models A B :=
  ⟨h,.of_zero (eq.mono fun _ hi => hi.mono fun _ hb => sub_eq_zero.mpr hb)⟩

lemma Models.congr {A' B' : OperatorFamily f X} (h : e.Models A B)
    (eq : ∀ᶠ i in f.V, ∀ᶠ b in cloud, A' i b = A i b)
    (eq' : ∀ᶠ i in f.V, ∀ᶠ b in cloud, B' i b = B i b) :
    e.Models A' B' :=
  (h.left.models_of_eq eq).trans (h.trans (h.mild.models_of_eq eq').symm)

end HeightScale
end OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison

end
end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison.LaurentApproximations
section

/-!
# Simultaneous Laurent approximations

Laurent matrices of bounded cost approximate a matched pair of operators at the archimedean and p-adic places.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel
open OAI.NumberTheory.Transcendence.Schanuel Filter OAI.NumberTheory.Transcendence.Schanuel.Calibration ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue

variable {p : ℕ} [Fact p.Prime]

namespace CalibrationProblem

variable (j : CalibrationProblem p)

/-- Adelic cost allowance. `true`: arc. `false`: common. -/
def fee : Bool → ℝ → ℕ → ℕ → ℝ
  | true => j.arc
  | false => j.common

lemma common_le_fee (a : Bool) {ε : ℝ} (h : 0 ≤ ε) (n b) :
    j.common ε n b ≤ j.fee a ε n b := by
  cases a
  · exact le_rfl
  · exact j.common_le_arc h n b

lemma fee_pos (a : Bool) {ε : ℝ} (h : 0 < ε) (n b) :
    0 < j.fee a ε n b :=
  (j.common_pos h ..).trans_le (j.common_le_fee a h.le ..)

lemma fee_mono (a : Bool) {ε δ : ℝ} (h : ε ≤ δ) (n b) :
    j.fee a ε n b ≤ j.fee a δ n b := by
  cases a
  · exact j.common_mono h ..
  · exact j.arc_mono h ..

lemma fee_add (a : Bool) (ε δ : ℝ) (n b) :
    j.fee a (ε + δ) n b = j.fee a ε n b + j.fee a δ n b := by
  cases a
  · exact j.common_add ..
  · exact j.arc_add ..

lemma fee_halves (a : Bool) (ε : ℝ) (n b) :
    j.fee a (ε/2) n b + j.fee a (ε/2) n b = j.fee a ε n b := by
  rw [← fee_add, add_halves]

lemma eventually_fee (a : Bool) {ε : ℝ} (h : 0 < ε) (n) (C : ℝ) :
    ∀ᶠ b in cloud, C ≤ j.fee a ε n b :=
  (j.eventually_common h n C).mono fun _ h' => h'.trans (j.common_le_fee a h.le ..)

end CalibrationProblem

namespace MetricComparison

def HeightScale.loc [HasFullValueGroup] (j : CalibrationProblem p) (f : SelectedScales j.plan) : HeightScale f where
  site := .fin LocalWeights.valuationPlace
  tf := j.T
  tf_pos := j.T_pos
  low _ := .of_forall fun _ => (one_div_pos.mpr (j.T_pos ..)).le

section PairedOperator

variable {q : Plan} {f : SelectedScales q} {X : Rack}

abbrev PairedOperator.panelArch (g : PairedOperator f X) : OperatorFamily f X :=
  fun i b => (g.arch i).mat b

abbrev PairedOperator.panelLoc (g : PairedOperator f X) : OperatorFamily f X :=
  fun i b => (g.loc i b).val

lemma PairedOperator.bounded_of_mild (g : PairedOperator f X)
    (h : (HeightScale.arch f).Mild g.panelArch)
    (h' : (HeightScale.arch f).Mild g⁻¹.panelArch) :
    g.Bounded := by
  obtain ⟨c,h⟩ := h
  obtain ⟨d,h'⟩ := h'
  refine ⟨max c d, ?_⟩
  filter_upwards [h.relax (le_max_left c d), h'.relax (le_max_right c d)] with i hi hi'
  filter_upwards [hi,hi'] with b hb hb'
  exact ⟨hb, hb'⟩

end PairedOperator

/-- Input for permitted programs. -/
def Input (p : ℕ) [Fact p.Prime] : Bool → Type
  | true => Sampling.Token p Key
  | false => Unit

abbrev Recipe (p : ℕ) [Fact p.Prime] (a : Bool) (X : Rack) :=
  ∀ n b, Input p a → Matrix (X n b) (X n b) (Laurent Key)

variable [HasFullValueGroup] {j : CalibrationProblem p} {f : SelectedScales j.plan} {w : Waist j.plan}

structure PairedEvaluations (u : LocalPriceExtension p) (s : ArchimedeanPhases j f w) where
  lamp : Sampling.PadicSelection u j f Key
  echo : lamp.AgreesWith s.r s.z
  y : f.I → ℕ → ℂˣ
  radius (i : f.I) (b : ℕ) :
    ν (y i b : ℂ) = Real.exp (s.r (f.n i) b .t / j.plan.h (f.n i))

namespace PairedEvaluations

variable {u : LocalPriceExtension p} {s : ArchimedeanPhases j f w} (d : PairedEvaluations u s)

def input : (a : Bool) → f.I → ℕ → Input p a
  | true => d.lamp.token
  | false => fun _ _ => ()

/-- Shift the arc phase while keeping all others. -/
def shift (i : f.I) (b : ℕ) : Key → ℂˣ
  | .t => d.y i b
  | .u => d.lamp.y i b .u
  | .seed => d.lamp.y i b .seed
  | .score => d.lamp.y i b .score

def point : Bool → f.I → ℕ → Key → ℂˣ
  | true => d.shift
  | false => d.lamp.y

lemma radius_shift (i b k) :
    ν (d.shift i b k : ℂ) = Real.exp (s.r (f.n i) b k / j.plan.h (f.n i)) := by
  cases k
  case t => exact d.radius ..
  all_goals exact d.echo.radius ..

lemma radius_point (a i b k) :
    ν (d.point a i b k : ℂ) = Real.exp (s.r (f.n i) b k / j.plan.h (f.n i)) := by
  cases a
  · exact d.echo.radius ..
  · exact d.radius_shift ..

lemma point_seed (a i b) : d.point a i b .seed = d.lamp.y i b .seed := by cases a <;> rfl
lemma point_score (a i b) : d.point a i b .score = d.lamp.y i b .score := by cases a <;> rfl
lemma point_u (a i b) : d.point a i b .u = d.lamp.y i b .u := by cases a <;> rfl

variable {a : Bool} {X Y : Rack}

abbrev batch (A : Recipe p a X) (i : f.I) (b : ℕ) :=
  A (f.n i) b (d.input a i b)

def runArch (A : Recipe p a X) : OperatorFamily f X :=
  fun i b => Laurent.run (Sampling.arch j f i b) (s.z i b) (d.batch A i b)

def runLoc (A : Recipe p a X) : OperatorFamily f X :=
  fun i b => Laurent.run (d.lamp.π i b) (d.point a i b) (d.batch A i b)

structure Legal (A : Recipe p a X) : Prop where
  paid : ∀ ε, 0 < ε → ∀ᶠ i in f.V, ∀ᶠ b in cloud,
    Laurent.Paid (j.plan.μ (f.n i)) (j.fee a ε (f.n i) b) (d.batch A i b)
  pays : ∀ ε, 0 < ε → ∀ᶠ i in f.V, ∀ᶠ b in cloud,
    Laurent.Pays (d.lamp.place i b) (j.loc ε (f.n i) b) (d.batch A i b)

structure Cert (g : PairedOperator f X) (A : Recipe p a X) : Prop extends d.Legal A where
  arch : (HeightScale.arch f).Models (d.runArch A) g.panelArch
  loc : (HeightScale.loc j f).Models (d.runLoc A) g.panelLoc

def Allowed (a : Bool) (g : PairedOperator f X) : Prop :=
  ∃ A : Recipe p a X, d.Cert g A

variable {d}

lemma Allowed.one : d.Allowed a (1 : PairedOperator f X) := by
  refine ⟨1, ⟨⟨?_,?_⟩,?_,?_⟩⟩
  · exact fun _ h => .of_forall fun _ => .of_forall fun _ =>
      Laurent.Paid.one.mono (j.fee_pos _ h ..).le
  · exact fun _ h => .of_forall fun _ => .of_forall fun _ =>
      Laurent.Pays.one.mono (j.loc_pos h ..).le
  · rw [show d.runArch (1 : Recipe p a X) = 1 from funext fun _ => funext fun _ => Laurent.run_one ..]
    exact .one
  · rw [show d.runLoc (1 : Recipe p a X) = 1 from funext fun _ => funext fun _ => Laurent.run_one ..]
    exact .one

lemma Allowed.mul {g h : PairedOperator f X} (hg : d.Allowed a g) (hh : d.Allowed a h) :
    d.Allowed a (g*h) := by
  obtain ⟨A,hA⟩ := hg
  obtain ⟨B,hB⟩ := hh
  refine ⟨A*B, ⟨⟨?_,?_⟩,?_,?_⟩⟩
  · intro ε h
    filter_upwards [hA.paid _ (half_pos h), hB.paid _ (half_pos h)] with i hi ki
    filter_upwards [hi,ki] with b hb kb
    rw [← CalibrationProblem.fee_halves]
    exact hb.mul kb
  · intro ε h
    filter_upwards [hA.pays _ (half_pos h), hB.pays _ (half_pos h)] with i hi ki
    filter_upwards [hi,ki] with b hb kb
    rw [← CalibrationProblem.loc_halves]
    exact hb.mul kb
  · rw [show d.runArch (A*B) = d.runArch A * d.runArch B
      from funext fun _ => funext fun _ => Laurent.run_mul ..]
    exact hA.arch.mul hB.arch
  · rw [show d.runLoc (A*B) = d.runLoc A * d.runLoc B
      from funext fun _ => funext fun _ => Laurent.run_mul ..]
    exact hA.loc.mul hB.loc

open scoped Kronecker in
lemma Allowed.par {g : PairedOperator f X} {h : PairedOperator f Y}
    (hg : d.Allowed a g) (hh : d.Allowed a h) :
    d.Allowed a (g.par h) := by
  obtain ⟨A,hA⟩ := hg
  obtain ⟨B,hB⟩ := hh
  let C : Recipe p a (X.prod Y) := fun n b τ => A n b τ ⊗ₖ B n b τ
  refine ⟨C, ⟨⟨?_,?_⟩,?_,?_⟩⟩
  · intro ε h
    filter_upwards [hA.paid _ (half_pos h), hB.paid _ (half_pos h)] with i hi ki
    filter_upwards [hi,ki] with b hb kb
    rw [← CalibrationProblem.fee_halves]
    exact hb.kronecker kb
  · intro ε h
    filter_upwards [hA.pays _ (half_pos h), hB.pays _ (half_pos h)] with i hi ki
    filter_upwards [hi,ki] with b hb kb
    rw [← CalibrationProblem.loc_halves]
    exact hb.kronecker kb
  · rw [show d.runArch C = (d.runArch A).par (d.runArch B)
      from funext fun _ => funext fun _ => Laurent.run_kronecker ..]
    exact hA.arch.par hB.arch
  · rw [show d.runLoc C = (d.runLoc A).par (d.runLoc B)
      from funext fun _ => funext fun _ => Laurent.run_kronecker ..]
    exact hA.loc.par hB.loc

lemma Allowed.mild_arch {g : PairedOperator f X} (hg : d.Allowed a g) :
    (HeightScale.arch f).Mild g.panelArch := hg.choose_spec.arch.mild

lemma Allowed.mild_loc {g : PairedOperator f X} (hg : d.Allowed a g) :
    (HeightScale.loc j f).Mild g.panelLoc := hg.choose_spec.loc.mild

variable (d)

def scope (a : Bool) : Scope f where
  ok g := d.Allowed a g ∧ d.Allowed a g⁻¹
  one := ⟨.one, by rw [inv_one]; exact .one⟩
  mul h k := ⟨h.1.mul k.1, by rw [mul_inv_rev]; exact k.2.mul h.2⟩
  inv h := ⟨h.2, by rw [inv_inv]; exact h.1⟩
  par h k := ⟨h.1.par k.1, by rw [PairedOperator.inv_par]; exact h.2.par k.2⟩
  bounded h := PairedOperator.bounded_of_mild _ h.1.mild_arch h.2.mild_arch

def permit : OperatorAdmissibility f where
  arc := d.scope true
  same := {
    ok g := (d.scope false).ok g ∧ (d.scope true).ok g
    one := ⟨(d.scope _).one,(d.scope _).one⟩
    mul h k := ⟨(d.scope _).mul h.1 k.1,(d.scope _).mul h.2 k.2⟩
    inv h := ⟨(d.scope _).inv h.1,(d.scope _).inv h.2⟩
    par h k := ⟨(d.scope _).par h.1 k.1,(d.scope _).par h.2 k.2⟩
    bounded h := (d.scope _).bounded h.1 }
  incl h := h.2

lemma permit_arc_iff (g : PairedOperator f X) :
    d.permit.arc.ok g ↔ d.Allowed true g ∧ d.Allowed true g⁻¹ := Iff.rfl

lemma permit_same_iff (g : PairedOperator f X) :
    d.permit.same.ok g ↔ (∀ a, d.Allowed a g) ∧ (∀ a, d.Allowed a g⁻¹) :=
  ⟨fun h => ⟨fun | false => h.1.1 | true => h.2.1, fun | false => h.1.2 | true => h.2.2⟩,
    fun h => ⟨⟨h.1 _,h.2 _⟩,⟨h.1 _,h.2 _⟩⟩⟩

omit [HasFullValueGroup] in
lemma pmat_base {v : Places.Place} {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] (e : X ≃ Y) : MatrixHeight.LocalBound v 0 (e.pmat ℂ) := by
  rw [← Matrix.mul_one (e.pmat ℂ), Equiv.pmat_mul]
  exact MatrixHeight.LocalBound.one.submatrix e.symm.injective Function.injective_id

omit [HasFullValueGroup] in
lemma pmat_laur {v : Places.Place} {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] (e : X ≃ Y) : Laurent.Pays v 0 (e.pmat (Laurent Key)) := by
  intro z _
  rw [Laurent.run, Equiv.pmat_map]
  exact pmat_base _

lemma allowed_perm {r : PairedOperator.Routing f X}
    (e : ∀ n b, Input p a → Equiv.Perm (X n b))
    (h : ∀ᶠ i in f.V, ∀ᶠ b in cloud, e (f.n i) b (d.input a i b) = r i b) :
    d.Allowed a (PairedOperator.perm f X r) := by
  refine ⟨(fun n b τ => (e n b τ).pmat _), ⟨⟨?_,?_⟩,?_,?_⟩⟩
  · intro _ h
    refine .of_forall fun _ => .of_forall fun _ => ?_
    exact Laurent.Paid.mono (MatrixHeight.MeanMajorant.zero fun _ => pmat_laur _) (j.fee_pos _ h ..).le
  · intro _ h
    exact .of_forall fun _ => .of_forall fun _ => (pmat_laur _).mono (j.loc_pos h ..).le
  · apply HeightScale.Mild.models_of_eq
    · exact ⟨0, .of_forall fun _ => .of_forall fun _ => by rw [zero_div]; exact pmat_base _⟩
    exact h.mono fun _ hi => hi.mono fun _ hb => by rw [runArch,batch,hb]; exact Equiv.pmat_map ..
  · apply HeightScale.Mild.models_of_eq
    · exact ⟨0, .of_forall fun _ => .of_forall fun _ => by rw [zero_div]; exact pmat_base _⟩
    exact h.mono fun _ hi => hi.mono fun _ hb => by rw [runLoc,batch,hb]; exact Equiv.pmat_map ..

lemma scope_perm {r : PairedOperator.Routing f X}
    (e : ∀ n b, Input p a → Equiv.Perm (X n b))
    (h : ∀ᶠ i in f.V, ∀ᶠ b in cloud, e (f.n i) b (d.input a i b) = r i b) :
    (d.scope a).ok (PairedOperator.perm f X r) := by
  refine ⟨d.allowed_perm _ h, ?_⟩
  rw [PairedOperator.inv_perm]
  exact d.allowed_perm (fun n b τ => (e n b τ).symm)
    (h.mono fun _ hi => hi.mono fun _ hb => congrArg _ hb)

/-- ArithmeticArcs permits adaptive routings (can read the p-adic results). -/
lemma permit_arc_perm {r : PairedOperator.Routing f X}
    (e : ∀ n b, Sampling.Token p Key → Equiv.Perm (X n b))
    (h : ∀ᶠ i in f.V, ∀ᶠ b in cloud, e (f.n i) b (d.lamp.token i b) = r i b) :
    d.permit.arc.ok (PairedOperator.perm f X r) :=
  d.scope_perm (a := true) e h

lemma permit_same_perm {r : PairedOperator.Routing f X}
    (e : ∀ n b, Equiv.Perm (X n b))
    (h : ∀ᶠ i in f.V, ∀ᶠ b in cloud, e (f.n i) b = r i b) :
    d.permit.same.ok (PairedOperator.perm f X r) :=
  ⟨d.scope_perm (fun n b _ => e n b) h, d.scope_perm (fun n b _ => e n b) h⟩

end PairedEvaluations
end MetricComparison
end OAI.NumberTheory.Transcendence.PadicSchanuel

end
end
