import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part013Grid
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part023PowBound
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part035Reindex
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.Order.Filter.FilterProduct

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Specialization.Frame
section

/-!
# Frames for mixed Tate filtrations

The columns of degree at most `n` span the filtration step of index `-n`. Griffiths
transversality allows differentiation to raise the degree by at most one.

The dormant frame splits the weights, with degree `w` corresponding to Tate weight `-2w`. In
these coordinates a map preserves both the weights and the dormant filtration precisely when
it has degree zero.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization

open Matrix

/-- Weight-preserving (weight degree is nondecreasing). -/
abbrev PreservesWeights {ι κ R : Type*} [Zero R]
    (s : ι → ℕ) (t : κ → ℕ) (M : Matrix κ ι R) : Prop :=
  ShiftGE (fun i => (t i : ℤ)) (fun i => (s i : ℤ)) 0 M

/-- Flag-preserving in split coordinates (degree is nonincreasing). -/
abbrev PreservesFlag {ι κ R : Type*} [Zero R]
    (s : ι → ℕ) (t : κ → ℕ) (M : Matrix κ ι R) : Prop :=
  ShiftGE (fun i => -(t i : ℤ)) (fun i => -(s i : ℤ)) 0 M

/-- Pure in split coordinates (homogeneous of shift zero). -/
abbrev PreservesDegree {ι κ R : Type*} [Zero R]
    (s : ι → ℕ) (t : κ → ℕ) (M : Matrix κ ι R) : Prop :=
  ShiftHomog (fun i => (t i : ℤ)) (fun i => (s i : ℤ)) 0 M

/-- A flag frame. -/

structure Frame (ι R : Type*) [Fintype ι] [DecidableEq ι] [CommRing R] where
  degree : ι → ℕ
  basis : GL ι R

variable {ι κ σ R S : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fintype σ] [DecidableEq σ] [CommRing R] [CommRing S]

lemma Frame.ext {F G : Frame ι R} (hd : F.degree = G.degree) (hb : F.basis = G.basis) : F = G := by
  cases F; cases G; congr
namespace Frame

/-- Forward (frame → ambient). -/
abbrev mat (F : Frame ι R) := F.basis.val
/-- Backward (ambient → frame), i.e. coordinates. -/
abbrev coor (F : Frame ι R) := (F.basis⁻¹).val

/-- Splits weights if the degrees are weights. -/
abbrev SplitsWeights (F : Frame ι R) : Prop := PreservesWeights F.degree F.degree F.mat

lemma SplitsWeights.coor {F : Frame ι R} (h : F.SplitsWeights) : PreservesWeights F.degree F.degree F.coor :=
  h.inv

lemma mat_mul_coor (F : Frame ι R) : F.mat * F.coor = 1 := Units.mul_inv _
lemma coor_mul_mat (F : Frame ι R) : F.coor * F.mat = 1 := Units.inv_mul _

/-- Transport of a frame. -/
def map (f : R →+* S) (F : Frame ι R) : Frame ι S :=
  ⟨F.degree, GeneralLinearGroup.map f F.basis⟩

lemma mat_map (f : R →+* S) (F : Frame ι R) :
    (F.map f).mat = F.mat.map f := rfl

lemma coor_map (f : R →+* S) (F : Frame ι R) :
    (F.map f).coor = F.coor.map f := rfl

/-- Change to the frame coordinates of a map in ambient coordinates. -/
def Twist (F : Frame ι R) (G : Frame κ R) (M : Matrix κ ι R) : Matrix κ ι R :=
  G.coor * M * F.mat

lemma twist_one (F : Frame ι R) : Twist F F 1 = 1 := by
  rw [Twist, Matrix.mul_one, coor_mul_mat]

lemma twist_mul (F : Frame ι R) (G : Frame κ R) (H : Frame σ R)
    (M : Matrix σ κ R) (N : Matrix κ ι R) :
    Twist F H (M * N) = Twist G H M * Twist F G N := by
  unfold Twist
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc G.mat, mat_mul_coor, Matrix.one_mul]

lemma untwist (F : Frame ι R) (G : Frame κ R) (M : Matrix κ ι R) :
    G.mat * Twist F G M * F.coor = M := by
  rw [Twist, ← Matrix.mul_assoc, ← Matrix.mul_assoc G.mat,
    mat_mul_coor, Matrix.one_mul, Matrix.mul_assoc, mat_mul_coor, Matrix.mul_one]

lemma twist_untwist (F : Frame ι R) (G : Frame κ R) (M : Matrix κ ι R) :
    Twist F G (G.mat * M * F.coor) = M := by
  rw [Twist, ← Matrix.mul_assoc, ← Matrix.mul_assoc G.coor,
    coor_mul_mat, Matrix.one_mul, Matrix.mul_assoc, coor_mul_mat, Matrix.mul_one]

lemma map_twist (f : R →+* S) (F : Frame ι R) (G : Frame κ R) (M : Matrix κ ι R) :
    (Twist F G M).map f =
      Twist (F.map f) (G.map f) (M.map f) := by
  rw [Twist, Twist, Matrix.map_mul, Matrix.map_mul, mat_map, coor_map]

/-- Flag-arrow condition. -/
abbrev Arrow (F : Frame ι R) (G : Frame κ R) (M : Matrix κ ι R) : Prop :=
  PreservesFlag F.degree G.degree (Twist F G M)

/-- Strict quotient condition: compatible, with a section compatible
with the flags. -/
def Surj (F : Frame ι R) (G : Frame κ R) (M : Matrix κ ι R) : Prop :=
  Arrow F G M ∧ ∃ P, Arrow G F P ∧ M * P = 1

/-- Strict subobject condition: compatible, with a retraction compatible
with the flags. -/
def Inj (F : Frame ι R) (G : Frame κ R) (M : Matrix κ ι R) : Prop :=
  Arrow F G M ∧ ∃ P, Arrow G F P ∧ P * M = 1

/-- Compatibility used on dormant splittings. -/
abbrev Central (F : Frame ι R) (G : Frame κ R) (M : Matrix κ ι R) : Prop :=
  PreservesDegree F.degree G.degree (Twist F G M)

/-- Membership in the step of index `-n`. -/
def Mem (F : Frame ι R) (n : ℕ) (v : ι → R) : Prop :=
  ∀ i, n < F.degree i → (F.coor *ᵥ v) i = 0

end Frame

/-- A family of frames, with fixed degrees (properties of the
family are demanded only locally at zero). -/
structure Arc (ι : Type*) [Fintype ι] [DecidableEq ι] where
  degree : ι → ℕ
  basis : ℂ → GL ι ℂ

namespace Arc

open Filter Topology
open scoped Matrix.Norms.Operator

def atPt (A : Arc ι) (z : ℂ) : Frame ι ℂ := ⟨A.degree, A.basis z⟩

abbrev mat (A : Arc ι) (z : ℂ) := (A.atPt z).mat
abbrev coor (A : Arc ι) (z : ℂ) := (A.atPt z).coor

def Hol (A : Arc ι) : Prop :=
  AnalyticAt ℂ A.mat 0

/-- Holomorphic across zero and satisfies transversality. -/
def Transverse (A : Arc ι) : Prop :=
  A.Hol ∧ ∀ᶠ z in 𝓝 (0 : ℂ),
    ShiftGE (fun i => -(A.degree i : ℤ)) (fun i => -(A.degree i : ℤ)) (-1)
      (A.coor z * deriv A.mat z)

/-- Strict surjection in a punctured neighborhood, with tame lifts. -/
def Surj (A : Arc ι) (B : Arc κ) (M : Matrix κ ι ℂ) : Prop :=
  ∃ N : ℕ, ∀ᶠ z in 𝓝[≠] (0 : ℂ), Frame.Arrow (A.atPt z) (B.atPt z) M ∧
    ∃ P, Frame.Arrow (B.atPt z) (A.atPt z) P ∧
      M * P = 1 ∧ ‖P‖ ≤ (‖z‖ ^ N)⁻¹

/-- Strict injection in a punctured neighborhood, with tame retractions. -/
def Inj (A : Arc ι) (B : Arc κ) (M : Matrix κ ι ℂ) : Prop :=
  ∃ N : ℕ, ∀ᶠ z in 𝓝[≠] (0 : ℂ), Frame.Arrow (A.atPt z) (B.atPt z) M ∧
    ∃ P, Frame.Arrow (B.atPt z) (A.atPt z) P ∧
      P * M = 1 ∧ ‖P‖ ≤ (‖z‖ ^ N)⁻¹

end Arc

end OAI.NumberTheory.Transcendence.Schanuel.Specialization

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Germ
section

/-!
# Exponential bounds on ultrafilter germs

For a scale tending to infinity, bound a germ by an exponential in the scale. Quantifying over
some or all positive exponents, with either sign, gives four growth and decay conditions. The
scalar estimates extend entrywise to matrices.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

open Filter

variable {ι A B : Type*}

/-- Shorthand for `Germ u.toFilter`. -/
abbrev UltraGerm (u : Ultrafilter ι) (α : Type*) := Germ u.toFilter α

/-- Shorthand for coercion to germs at an explicit ultrafilter. -/
abbrev seqGerm (u : Ultrafilter ι) {A : Type*} (x : ι → A) : UltraGerm u A := x

/-- A log-scale tending to +infinity. -/
structure LogScale (u : Ultrafilter ι) where
  height : ι → ℝ
  grows : Tendsto height u atTop

/-- The level of control. -/
inductive Regime
| mild | sub | low | tiny

namespace LogScale

variable {u : Ultrafilter ι} (r : LogScale u)

def log : LogScale u :=
  ⟨fun i => Real.log (r.height i), Real.tendsto_log_atTop.comp r.grows⟩

/-- The germwise bound `‖x‖ ≤ exp (c * r)`. -/
def Bound [Norm A] (x : UltraGerm u A) (c : ℝ) : Prop :=
  x.map (‖·‖) ≤ seqGerm u (fun i => Real.exp (c * r.height i))

lemma bound_seqGerm [Norm A] (x : ι → A) (c : ℝ) :
    r.Bound (seqGerm u x) c ↔ ∀ᶠ i in u, ‖x i‖ ≤ Real.exp (c * r.height i) :=
  Germ.coe_le (f := fun i => ‖x i‖)

def quant (q : Regime) (p : ℝ → Prop) : Prop :=
  match q with
  | .mild => ∃ c : ℝ, 0 < c ∧ p c
  | .sub => ∀ c : ℝ, 0 < c → p c
  | .low => ∃ c : ℝ, 0 < c ∧ p (-c)
  | .tiny => ∀ c : ℝ, 0 < c → p (-c)

section

variable [Norm A]

def Good (q : Regime) (x : UltraGerm u A) : Prop :=
  quant q (r.Bound x)

/-- `∃ c : ℝ, 0 < c ∧ ‖x‖ ≤ exp (c * r)`. -/
abbrev Mild : UltraGerm u A → Prop := r.Good .mild

lemma mild_seqGerm (x : ι → A) :
    r.Mild (seqGerm u x) ↔ ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in u, ‖x i‖ ≤ Real.exp (c * r.height i) := by
  simp only [Mild, Good, quant, bound_seqGerm]

/-- `∀ c : ℝ, 0 < c → ‖x‖ ≤ exp (c * r)`. -/
abbrev Sub : UltraGerm u A → Prop := r.Good .sub

lemma sub_seqGerm (x : ι → A) :
    r.Sub (seqGerm u x) ↔ ∀ c : ℝ, 0 < c → ∀ᶠ i in u, ‖x i‖ ≤ Real.exp (c * r.height i) := by
  simp only [Sub, Good, quant, bound_seqGerm]

/-- `∃ c : ℝ, 0 < c ∧ ‖x‖ ≤ exp (-c * r)`. -/
abbrev Low : UltraGerm u A → Prop := r.Good .low

lemma low_seqGerm (x : ι → A) :
    r.Low (seqGerm u x) ↔ ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in u, ‖x i‖ ≤ Real.exp (-c * r.height i) := by
  simp only [Low, Good, quant, bound_seqGerm]

/-- `∀ c : ℝ, 0 < c → ‖x‖ ≤ exp (-c * r)`. -/
abbrev Tiny : UltraGerm u A → Prop := r.Good .tiny

lemma tiny_seqGerm (x : ι → A) :
    r.Tiny (seqGerm u x) ↔ ∀ c : ℝ, 0 < c → ∀ᶠ i in u, ‖x i‖ ≤ Real.exp (-c * r.height i) := by
  simp only [Tiny, Good, quant, bound_seqGerm]

lemma bound_log (x : ι → A) (c : ℝ) :
    r.log.Bound (seqGerm u x) c ↔ ∀ᶠ i in u, ‖x i‖ ≤ r.height i ^ c := by
  rw [bound_seqGerm]
  apply eventually_congr
  filter_upwards [r.grows.eventually (eventually_gt_atTop 0)] with i hi
  rw [Real.rpow_def_of_pos hi, mul_comm _ c]; rfl

lemma sub_log (x : ι → A) :
    r.log.Sub (seqGerm u x) ↔ ∀ c : ℝ, 0 < c → ∀ᶠ i in u, ‖x i‖ ≤ r.height i ^ c := by
  simp only [Sub, Good, quant, bound_log]

lemma Bound.mono {r : LogScale u} {x : UltraGerm u A} {a b : ℝ}
    (h : r.Bound x a) (hab : a ≤ b) : r.Bound x b :=
  le_trans h (Germ.coe_le.mpr (by
    filter_upwards [r.grows.eventually (eventually_ge_atTop 0)] with i hi
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hi)))

variable {r} {q : Regime} {x y : UltraGerm u A}

lemma quant_imp {p p' : ℝ → Prop} (hh : quant q p) (h : ∀ c : ℝ, p c → p' c) :
    quant q p' := by
  cases q
  · obtain ⟨c,hc,k⟩ := hh
    exact ⟨c, hc, h _ k⟩
  · exact fun c hc => h _ (hh c hc)
  · obtain ⟨c,hc,k⟩ := hh
    exact ⟨c, hc, h _ k⟩
  · exact fun c hc => h _ (hh c hc)

lemma Good.mono [Norm B] {y : UltraGerm u B} (hx : r.Good q x) (hy : y.map (‖·‖) ≤ x.map (‖·‖)) :
    r.Good q y :=
  quant_imp hx (fun _ h => le_trans hy h)

lemma Good.toLow (hx : r.Tiny x) : r.Low x := ⟨1, one_pos, hx _ one_pos⟩

lemma Good.toSub (hx : r.Low x) : r.Sub x := by
  obtain ⟨a, ha, h⟩ := hx
  intro b hb
  exact Bound.mono h (by linarith)

lemma Good.toMild (hx : r.Sub x) : r.Mild x := ⟨1, one_pos, hx _ one_pos⟩

lemma Good.ofTiny (hx : r.Tiny x) : r.Good q x := by
  cases q
  · exact hx.toLow.toSub.toMild
  · exact hx.toLow.toSub
  · exact hx.toLow
  · exact hx

lemma Good.isMild (hx : r.Good q x) : r.Mild x := by
  cases q
  · exact hx
  · exact hx.toMild
  · exact hx.toSub.toMild
  · exact hx.toLow.toSub.toMild

lemma Good.map [Norm B] (hx : r.Good q x) (f : A → B) (hf : ∀ x, ‖f x‖ ≤ ‖x‖) :
    r.Good q (x.map f) := by
  apply hx.mono
  clear hx
  induction x using Germ.inductionOn with
  | _ x => exact (Germ.coe_le (f := fun i => ‖f (x i)‖)).mpr (.of_forall (fun i => hf (x i)))

variable (r)

lemma grows_exp {a : ℝ} (ha : 0 < a) :
    Tendsto (fun i => Real.exp (a * r.height i)) u.toFilter atTop :=
  Real.tendsto_exp_atTop.comp (r.grows.const_mul_atTop ha)

lemma sub_of_bounded {x : ι → A} (c : ℝ) (hx : ∀ᶠ i in u, ‖x i‖ ≤ c) :
    r.Sub (seqGerm u x) := by
  rw [sub_seqGerm]
  intro a ha
  filter_upwards [hx, (r.grows_exp ha).eventually (eventually_ge_atTop c)] with _ h g
  exact h.trans g

lemma sub_const (x : A) : r.Sub (x : UltraGerm u A) :=
  r.sub_of_bounded ‖x‖ (.of_forall (fun _ => le_rfl))

end

variable {q : Regime}

section

variable [SeminormedAddCommGroup A]

lemma good_zero : r.Good q (0 : UltraGerm u A) := by
  apply Good.ofTiny
  change r.Tiny (seqGerm u (fun _ => (0 : A)))
  rw [tiny_seqGerm]
  exact fun _ _ => .of_forall (by intro i; rw [norm_zero]; exact (Real.exp_pos _).le)

variable {r} {x y : UltraGerm u A}

lemma Good.neg (hx : r.Good q x) : r.Good q (-x) :=
  hx.map (-·) (fun _ => (norm_neg _).le)

lemma Bound.add {c d : ℝ} (hx : r.Bound x c) (hy : r.Bound y c) (h : c < d) :
    r.Bound (x + y) d := by
  induction x using Germ.inductionOn
  induction y using Germ.inductionOn
  rename_i x y
  refine (bound_seqGerm r (x+y) _).mpr ?_
  filter_upwards [(bound_seqGerm r x _).mp hx, (bound_seqGerm r y _).mp hy,
    (r.grows_exp (sub_pos.mpr h)).eventually (eventually_ge_atTop 2)] with i h₁ h₂ h₃
  rw [Pi.add_apply]
  refine ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans ?_
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le).trans
  rw [← Real.exp_add, sub_mul, sub_add_cancel]

lemma Good.add (hx : r.Good q x) (hy : r.Good q y) : r.Good q (x + y) := by
  cases q
  · obtain ⟨a, ha, h⟩ := hx
    obtain ⟨b, hb, g⟩ := hy
    exact ⟨max a b + 1, by positivity, Bound.add (h.mono (le_max_left ..))
      (g.mono (le_max_right ..)) (lt_add_one _)⟩
  · intro c hc
    exact Bound.add (hx _ (half_pos hc)) (hy _ (half_pos hc)) (half_lt_self hc)
  · obtain ⟨a, ha, h⟩ := hx
    obtain ⟨b, hb, g⟩ := hy
    exact ⟨min a b / 2, by positivity,
      Bound.add (h.mono (neg_le_neg (min_le_left ..))) (g.mono (neg_le_neg (min_le_right ..)))
        (neg_lt_neg (half_lt_self (by positivity)))⟩
  · intro c hc
    have hd : 0 < c + 1 := by positivity
    exact Bound.add (hx _ hd) (hy _ hd) (neg_lt_neg (lt_add_one _))

lemma Good.sub (hx : r.Good q x) (hy : r.Good q y) : r.Good q (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

def goodGroup (r : LogScale u) (q : Regime) : AddSubgroup (UltraGerm u A) := {
  carrier := Set.ofPred (r.Good q)
  zero_mem' := r.good_zero
  , add_mem' := Good.add
  neg_mem' := Good.neg }

lemma good_sum (r : LogScale u) {I : Type*} {s : Finset I} {f : I → UltraGerm u A}
    (h : ∀ i ∈ s, r.Good q (f i)) : r.Good q (∑ i ∈ s, f i) := by
  change ∑ i ∈ s, f i ∈ r.goodGroup q
  apply AddSubgroup.sum_mem; exact h

end

section

variable [SeminormedRing A]

lemma sub_one : r.Sub (1 : UltraGerm u A) := r.sub_const (1 : A)
lemma mild_one : r.Mild (1 : UltraGerm u A) := r.sub_one.toMild

variable {r} {x y : UltraGerm u A}

lemma Bound.mul {a b : ℝ} (hx : r.Bound x a) (hy : r.Bound y b) :
    r.Bound (x * y) (a + b) := by
  induction x using Germ.inductionOn
  induction y using Germ.inductionOn
  rename_i x y
  refine (bound_seqGerm r (x*y) _).mpr ?_
  filter_upwards [(bound_seqGerm r x _).mp hx, (bound_seqGerm r y _).mp hy] with i h₁ h₂
  rw [Pi.mul_apply, add_mul, Real.exp_add]
  exact (norm_mul_le _ _).trans (mul_le_mul h₁ h₂ (norm_nonneg _) (Real.exp_pos _).le)

lemma Good.tiny_mul (hx : r.Tiny x) (hy : r.Mild y) : r.Tiny (x * y) := by
  obtain ⟨b,hb,g⟩ := hy
  exact fun c hc => (Bound.mul (hx _ (add_pos hc hb)) g).mono (by linarith)

lemma Good.mul_tiny (hx : r.Mild x) (hy : r.Tiny y) : r.Tiny (x * y) := by
  obtain ⟨a,ha,h⟩ := hx
  exact fun c hc => (Bound.mul h (hy _ (add_pos hc ha))).mono (by linarith)

lemma Good.low_mul (hx : r.Low x) (hy : r.Sub y) : r.Low (x * y) := by
  obtain ⟨a,ha,h⟩ := hx
  exact ⟨a/2, half_pos ha, (Bound.mul h (hy _ (half_pos ha))).mono (by linarith)⟩

lemma Good.mul_low (hx : r.Sub x) (hy : r.Low y) : r.Low (x * y) := by
  obtain ⟨b,hb,g⟩ := hy
  exact ⟨b/2, half_pos hb, (Bound.mul (hx _ (half_pos hb)) g).mono (by linarith)⟩

lemma Good.mul (hx : r.Good q x) (hy : r.Good q y) : r.Good q (x * y) := by
  cases q
  · obtain ⟨a,ha,h⟩ := hx
    obtain ⟨b,hb,g⟩ := hy
    exact ⟨_, add_pos ha hb, Bound.mul h g⟩
  · exact fun c hc => (Bound.mul (hx _ (half_pos hc)) (hy _ (half_pos hc))).mono (by linarith)
  · exact hx.low_mul hy.toSub
  · exact hx.tiny_mul hy.isMild

def mildRing (r : LogScale u) : Subring (UltraGerm u A) where
  toAddSubgroup := r.goodGroup .mild
  one_mem' := r.mild_one
  mul_mem' := fun {a b} => Good.mul (x := a) (y := b) (r := r) (q := .mild)

def subRing (r : LogScale u) : Subring (UltraGerm u A) where
  toAddSubgroup := r.goodGroup .sub
  one_mem' := r.sub_one
  mul_mem' := fun {a b} => Good.mul (x := a) (y := b) (r := r) (q := .sub)

end

section

variable {r s : LogScale u} [Norm A] {x : UltraGerm u A}

/-- Transfer of boundedness between scales with an asymptotic gap. -/
lemma Good.stepUp (hx : r.Mild x) (h : ∀ c : ℝ, ∀ᶠ i in u, c * r.height i ≤ s.height i) :
    s.Sub x := by
  obtain ⟨c, -, hx⟩ := hx
  intro d hd
  exact le_trans hx (Germ.coe_le.mpr (by
    filter_upwards [h (c/d)] with i hi
    apply Real.exp_le_exp.mpr
    rwa [← div_le_iff₀' hd, mul_div_right_comm]))

lemma Good.stepDn (hx : s.Low x) (h : ∀ c : ℝ, ∀ᶠ i in u, c * r.height i ≤ s.height i) :
    r.Tiny x := by
  obtain ⟨d, hd, hx⟩ := hx
  intro c _
  exact le_trans hx (Germ.coe_le.mpr (by
    filter_upwards [h (c/d)] with i hi
    apply Real.exp_le_exp.mpr
    rwa [neg_mul, neg_mul, neg_le_neg_iff, ← div_le_iff₀' hd, mul_div_right_comm]))

end

end LogScale

/-! ## Germ maps -/

section

variable [Semiring A] [Semiring B]

/-- Embedding by constant sequences. -/
def constGerm (u : Ultrafilter ι) : A →+* UltraGerm u A :=
  (Germ.coeRingHom _).comp (Pi.constRingHom _ _)

lemma constGerm_injective (u : Ultrafilter ι) : Function.Injective (constGerm u (A := A)) := by
  intro x y h
  exact (Germ.coe_eq (f := fun _ => x) (g := fun _ => y) |>.mp h).exists.choose_spec

lemma ultraGermCharZero (u : Ultrafilter ι) [CharZero A] : CharZero (UltraGerm u A) where
  cast_injective := by
    intro m n h
    exact CharZero.cast_injective (R := A) (constGerm_injective u (by simpa only [map_natCast] using h))

/-- Functoriality of the germ ring in the coefficient ring. -/
def germMap (u : Ultrafilter ι) (f : A →+* B) : UltraGerm u A →+* UltraGerm u B where
  toFun := Germ.map f
  map_zero' := by
    exact (Germ.coe_eq (f := fun _ => f 0)).mpr (.of_forall (fun _ => f.map_zero))
  map_one' := by
    exact (Germ.coe_eq (f := fun _ => f 1)).mpr (.of_forall (fun _ => f.map_one))
  map_add' x y := by
    induction x using Germ.inductionOn; induction y using Germ.inductionOn
    apply Germ.coe_eq.mpr
    exact .of_forall (fun _ => f.map_add _ _)
  map_mul' x y := by
    induction x using Germ.inductionOn; induction y using Germ.inductionOn
    apply Germ.coe_eq.mpr
    exact .of_forall (fun _ => f.map_mul _ _)

lemma germMap_constGerm (u : Ultrafilter ι) (f : A →+* B) (x : A) :
    germMap u f (constGerm u x) = constGerm u (f x) := rfl

lemma germMap_seqGerm (u : Ultrafilter ι) (f : A →+* B) (x : ι → A) :
    germMap u f (seqGerm u x) = seqGerm u (fun i => f (x i)) := rfl

end

/-- Inclusion on integer germs. -/
abbrev glow (u : Ultrafilter ι) : UltraGerm u ℤ →+* UltraGerm u ℂ :=
  germMap u (Int.castRingHom ℂ)

lemma LogScale.Good.glow {u : Ultrafilter ι} {r : LogScale u} {q : Regime} {z : UltraGerm u ℤ}
    (hz : r.Good q z) : r.Good q (glow u z) :=
  hz.map (fun a : ℤ => (a : ℂ)) (by intro a; rw [Complex.norm_intCast]; exact le_refl _)

/-! ## Applying bounds to matrices -/

namespace LogScale

variable {u : Ultrafilter ι}
variable {I J K : Type*}

/-- Entrywise bound for matrices. E.g., `r.All .mild M` asks that `∀ i j, r.Mild (M i j)`. -/
def All [Norm A] (r : LogScale u) (q : Regime) (M : Matrix I J (UltraGerm u A)) : Prop :=
  ∀ i j, r.Good q (M i j)

namespace All

variable {q : Regime} {r : LogScale u}
variable [SeminormedRing A] {M M' : Matrix I J (UltraGerm u A)} {N : Matrix J K (UltraGerm u A)}

lemma toMild (h : r.All q M) : r.All .mild M := fun i j => (h i j).isMild
lemma toSub (h : r.All .low M) : r.All .sub M := fun i j => (h i j).toSub
lemma toLow (h : r.All .tiny M) : r.All .low M := fun i j => (h i j).toLow

lemma zero : r.All q (0 : Matrix I J (UltraGerm u A)) :=
  fun _ _ => r.good_zero

lemma sub_one [DecidableEq I] : r.All .sub (1 : Matrix I I (UltraGerm u A)) := by
  intro i j
  rw [Matrix.one_apply]
  split
  · exact r.sub_one
  · exact r.good_zero

lemma constGerm (P : Matrix I J A) : r.All .sub (P.map (constGerm u)) := fun _ _ => r.sub_const _

lemma glow {P : Matrix I J (UltraGerm u ℤ)} (h : r.All q P) : r.All q (P.map (glow u)) :=
  fun i j => (h i j).glow

lemma add (h : r.All q M) (h' : r.All q M') : r.All q (M + M') :=
  fun i j => (h i j).add (h' i j)

lemma sub (h : r.All q M) (h' : r.All q M') : r.All q (M - M') :=
  fun i j => (h i j).sub (h' i j)

lemma neg (h : r.All q M) : r.All q (-M) :=
  fun i j => (h i j).neg

variable [Fintype J]

lemma mul (h : r.All q M) (h' : r.All q N) : r.All q (M * N) :=
  fun i k => r.good_sum (fun j _ => (h i j).mul (h' j k))

lemma tiny_mul (h : r.All .tiny M) (h' : r.All .mild N) : r.All .tiny (M * N) :=
  fun i k => r.good_sum (fun j _ => (h i j).tiny_mul (h' j k))

lemma mul_tiny (h : r.All .mild M) (h' : r.All .tiny N) : r.All .tiny (M * N) :=
  fun i k => r.good_sum (fun j _ => (h i j).mul_tiny (h' j k))

lemma low_mul (h : r.All .low M) (h' : r.All .sub N) : r.All .low (M * N) :=
  fun i k => r.good_sum (fun j _ => (h i j).low_mul (h' j k))

lemma mul_low (h : r.All .sub M) (h' : r.All .low N) : r.All .low (M * N) :=
  fun i k => r.good_sum (fun j _ => (h i j).mul_low (h' j k))

end All

end LogScale

/-- A matrix sequence as a matrix of germs. -/
def matrixGerm (u : Ultrafilter ι) {I J : Type*} (M : ι → Matrix I J A) : Matrix I J (UltraGerm u A) :=
  Matrix.of fun i j => seqGerm u (fun a => M a i j)

variable {I J K : Type*}

lemma matrixGerm_apply (u : Ultrafilter ι) (M : ι → Matrix I J A) (i : I) (j : J) :
    matrixGerm u M i j = seqGerm u (fun a => M a i j) := rfl

lemma matrixGerm_congr {u : Ultrafilter ι} {M N : ι → Matrix I J A} (h : M =ᶠ[u] N) :
    matrixGerm u M = matrixGerm u N := by
  ext i j
  exact Germ.coe_eq.mpr <| h.mono (fun _ ha => congrArg (· i j) ha)

lemma matrixGerm_eq {u : Ultrafilter ι} [Finite I] [Finite J] {M N : ι → Matrix I J A} :
    matrixGerm u M = matrixGerm u N ↔ M =ᶠ[u] N := by
  refine ⟨fun h => ?_, matrixGerm_congr⟩
  have : ∀ᶠ a in u, ∀ i j, M a i j = N a i j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      Germ.coe_eq.mp (congrArg (· i j) h)
  exact this.mono (fun _ ha => Matrix.ext ha)

lemma matrixGerm_surjective (u : Ultrafilter ι) : Function.Surjective
    (matrixGerm u : (ι → Matrix I J A) → _) := by
  intro x
  have hs : Function.Surjective (seqGerm u (A := A)) := fun y => Germ.inductionOn y fun f => ⟨f,rfl⟩
  choose M hM using fun i j => hs (x i j)
  exact ⟨fun a => Matrix.of fun i j => M i j a, Matrix.ext hM⟩

section

variable [Semiring A] (u : Ultrafilter ι) (M M' : ι → Matrix I J A)

lemma matrixGerm_add : matrixGerm u (fun a => M a + M' a) = matrixGerm u M + matrixGerm u M' := rfl

lemma matrixGerm_const (X : Matrix I J A) : matrixGerm u (fun _ => X) = X.map (constGerm u) := rfl

lemma matrixGerm_zero : matrixGerm u (fun _ => (0 : Matrix I J A)) = 0 := rfl

lemma matrixGerm_one [DecidableEq I] : matrixGerm u (fun _ => (1 : Matrix I I A)) = 1 := by
  rw [matrixGerm_const]
  exact Matrix.map_one _ (map_zero _) (map_one _)

lemma matrixGerm_smul (x : ι → A) : matrixGerm u (fun a => x a • M a) = seqGerm u x • matrixGerm u M := rfl

lemma matrixGerm_mul [Fintype J] (N : ι → Matrix J K A) :
    matrixGerm u (fun a => M a * N a) = matrixGerm u M * matrixGerm u N := by
  ext i k
  rw [Matrix.mul_apply]
  refine Eq.trans ?_
    (map_sum (Germ.coeRingHom u.toFilter) (fun j a => M a i j * N a j k) Finset.univ)
  apply Germ.coe_eq.mpr
  exact .of_forall (fun a => by beta_reduce; rw [Matrix.mul_apply, Finset.sum_apply])

end

lemma matrixGerm_sub [Ring A] (u : Ultrafilter ι) (M M' : ι → Matrix I J A) :
    matrixGerm u (fun a => M a - M' a) = matrixGerm u M - matrixGerm u M' := rfl

section

variable {u : Ultrafilter ι} [Norm A]

lemma LogScale.mild_uniform (r : LogScale u) {I : Type*} [Finite I] {x : I → UltraGerm u A}
    (h : ∀ i, r.Mild (x i)) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, r.Bound (x i) c := by
  choose c hc hc' using h
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove
  exact ⟨max 1 C, by positivity, fun i =>
    (hc' i).mono ((hC (Set.mem_range_self i)).trans (le_max_right _ _))⟩

lemma LogScale.low_uniform (r : LogScale u) {I : Type*} [Finite I] {x : I → UltraGerm u A}
    (h : ∀ i, r.Low (x i)) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, r.Bound (x i) (-c) := by
  cases isEmpty_or_nonempty I
  · exact ⟨1, one_pos, isEmptyElim⟩
  · choose c hc hc' using h
    obtain ⟨i₀,h₀⟩ := Finite.exists_min c
    exact ⟨_, hc i₀, fun i => (hc' i).mono (neg_le_neg (h₀ i))⟩

end

end OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

end
end
end

-- OAI.NumberTheory.Transcendence.MumfordTate.F.Spectral
section

/-!
# Spectral lemmas for F

Multiplicity bounds that generate a rank gap. Polynomial slot calculus.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.F
open Matrix Module Polynomial

variable {K L r : Type*} [Field K] [Field L] [DecidableEq r] [Fintype r]

lemma rank_shift_gen (A : Matrix r r K) (α : K) (n : ℕ) :
    ((A - α • 1) ^ n).rank + finrank K ↥(End.genEigenspace (toLin' A) α n) =
      Fintype.card r := by
  rw [End.genEigenspace_nat]
  let U := (A - α • 1) ^ n
  have he : toLin' U = (toLin' A - α • 1) ^ n := by
    change toLinAlgEquiv' _ = (toLinAlgEquiv' _ - α • 1) ^ _
    simp only [U, map_pow, map_sub, map_smul, map_one]
  rw [← he, ← finrank_pi K]
  exact (toLin' U).finrank_range_add_finrank_ker

lemma rank_shift (A : Matrix r r K) (α : K) :
    ((A - α • 1) ^ Fintype.card r).rank + A.charpoly.rootMultiplicity α =
      Fintype.card r := by
  rw [← charpoly_toLin', ← LinearMap.finrank_maxGenEigenspace_eq,
    End.maxGenEigenspace_eq_genEigenspace_finrank, finrank_pi]
  exact rank_shift_gen ..

lemma le_rank_shift (A : Matrix r r K) (α : K) (n : ℕ) :
    Fintype.card r ≤ ((A - α • 1) ^ n).rank + A.charpoly.rootMultiplicity α := by
  rw [← charpoly_toLin', ← rank_shift_gen A α n]
  exact Nat.add_le_add_left (LinearMap.finrank_genEigenspace_le ..) _

lemma le_rank_pow_split (A : Matrix r r K) (n m : ℕ)
    {h : K[X]} (hm : h.Monic) (hs : h.Splits)
    (hmul : ∀ β, h.IsRoot β → A.charpoly.rootMultiplicity β ≤ m) :
    Fintype.card r ≤ (aeval A (h ^ n)).rank + h.natDegree * m := by
  have hc : ∀ β ∈ h.roots, A.charpoly.rootMultiplicity β ≤ m := fun _ hb =>
    hmul _ (isRoot_of_mem_roots hb)
  rw [hs.natDegree_eq_card_roots]
  nth_rw 1 [hs.eq_prod_roots_of_monic hm]
  generalize h.roots = s at *
  induction s using Multiset.induction_on with
  | empty => simp
  | cons β s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_pow, map_mul, Multiset.card_cons, add_mul,
      map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
    let R := aeval A ((s.map fun x => X - C x).prod ^ n)
    let B := (A - β • 1) ^ n
    change _ ≤ (B * R).rank + _
    have hsyl := rank_add_rank_le_rank_mul_add_card B R
    have hb : Fintype.card r ≤ B.rank + m := (le_rank_shift A β n).trans
      (Nat.add_le_add_left (hc β (by simp)) _)
    have ih : Fintype.card r ≤ R.rank + s.card * m := ih fun x hx => hc _ (by simp [hx])
    omega

lemma matrix_map_aeval (j : K →+* L) (A : Matrix r r K) (g : K[X]) :
    (aeval A g).map j = aeval (A.map j) (g.map j) := by
  let := j.toAlgebra
  change _ = aeval _ (g.map (algebraMap K L))
  rw [aeval_map_algebraMap]
  exact (aeval_algHom_apply (Algebra.ofId K L).mapMatrix A g).symm

lemma multiplicity_factor (j : K →+* L) {h g : K[X]} (hs : h.Separable)
    (hc : IsCoprime h g) (n : ℕ) (β : L) (hb : (h.map j).IsRoot β) :
    ((h ^ n * g).map j).rootMultiplicity β = n := by
  have hg : ¬ (g.map j).IsRoot β := by
    intro hb'
    obtain ⟨a,b,e⟩ := hc.map (Polynomial.mapRingHom j)
    change a * h.map j + b * g.map j = 1 at e
    apply zero_ne_one' L
    simpa [hb.eq_zero, hb'.eq_zero] using congrArg (eval β) e
  have hs' : (h.map j).Separable := hs.map
  have hm : (h.map j).rootMultiplicity β = 1 :=
    le_antisymm (rootMultiplicity_le_one_of_separable hs' β)
      ((rootMultiplicity_pos hs'.ne_zero).mpr hb)
  have hg0 : g.map j ≠ 0 := by intro e; exact hg (by rw [e]; simp)
  rw [Polynomial.map_mul, Polynomial.map_pow]
  induction n with
  | zero => simpa using rootMultiplicity_eq_zero hg
  | succ n ih =>
    rw [pow_succ', mul_assoc, rootMultiplicity_mul, ih, hm, add_comm]
    exact mul_ne_zero hs'.ne_zero (mul_ne_zero (pow_ne_zero _ hs'.ne_zero) hg0)

/-- The local auxiliary polynomial: evaluate it on the matrix to project
into a space of dimension bounded by multiplicity times local degree. -/
lemma exists_factor_rank [CharZero K] [Algebra K L] [IsAlgClosed L]
    (A : Matrix r r K) {α : L} (ha : IsIntegral K α) :
    ∃ g : K[X], g.natDegree ≤ Fintype.card r ∧ aeval α g ≠ 0 ∧
      (aeval A g).rank ≤ (minpoly K α).natDegree *
        ((A.map (algebraMap K L)).charpoly.rootMultiplicity α) := by
  let h := minpoly K α
  have hm : h.Monic := minpoly.monic ha
  have hi : Irreducible h := minpoly.irreducible ha
  let n := multiplicity h A.charpoly
  obtain ⟨g, hg, hnd⟩ :=
    (finiteMultiplicity_of_degree_pos_of_monic (minpoly.degree_pos ha) hm
      A.charpoly_monic.ne_zero).exists_eq_pow_mul_and_not_dvd
  change A.charpoly = h ^ n * g at hg
  refine ⟨g, ?_, fun e => hnd (minpoly.dvd _ _ e), ?_⟩
  · rw [← charpoly_natDegree_eq_dim A]
    exact natDegree_le_of_dvd (by rw [hg]; exact dvd_mul_left ..) A.charpoly_monic.ne_zero
  let j := algebraMap K L
  have hmultip (β) (hb : (h.map j).IsRoot β) :
      (A.map j).charpoly.rootMultiplicity β = n := by
    rw [charpoly_map, hg]
    exact multiplicity_factor j hi.separable (hi.coprime_iff_not_dvd.mpr hnd) _ β hb
  have he : (h.map j).IsRoot α := by
    rw [IsRoot.def, eval_map_algebraMap]
    exact minpoly.aeval ..
  rw [hmultip _ he]
  have hr := le_rank_pow_split (A.map j) n n (hm.map j) (IsAlgClosed.splits _)
    fun β hb => (hmultip β hb).le
  rw [← Polynomial.map_pow, ← matrix_map_aeval, rank_map, natDegree_map] at hr
  have hs := rank_add_rank_le_rank_mul_add_card (aeval A (h ^ n)) (aeval A g)
  rw [← map_mul, ← hg, aeval_self_charpoly, rank_zero] at hs
  change _ ≤ h.natDegree * n
  omega

lemma root_mul_root [IsAlgClosed K] {A B : Matrix r r K} (hc : Commute A B)
    {μ : K} (hm : (A * B).charpoly.IsRoot μ) :
    ∃ α β, A.charpoly.IsRoot α ∧ B.charpoly.IsRoot β ∧ α * β = μ := by
  simp only [← charpoly_toLin', ← End.hasEigenvalue_iff_isRoot_charpoly] at hm ⊢
  let U := End.eigenspace (toLin' (A * B)) μ
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hm
  have hs : ∀ x ∈ U, toLin' B x ∈ U := by
    intro x hx
    unfold U
    rw [End.mem_eigenspace_iff,
      ← map_smul, ← End.mem_eigenspace_iff.mp hx, ← toLin'_mul_apply,
      ← toLin'_mul_apply, (hc.mul_left (Commute.refl _)).eq]
  obtain ⟨β,hb⟩ := End.exists_eigenvalue ((toLin' B).restrict hs)
  obtain ⟨⟨x,hx⟩,he,h0⟩ := hb.exists_hasEigenvector
  have hxB : toLin' B x = β • x :=
    congrArg Subtype.val (End.mem_eigenspace_iff.mp he)
  have hx0 : x ≠ 0 := fun e => h0 (Subtype.ext e)
  have hxAB : β • toLin' A x = μ • x := by
    rw [← map_smul, ← hxB, ← toLin'_mul_apply]
    exact End.mem_eigenspace_iff.mp hx
  have hb' : End.HasEigenvalue (toLin' B) β :=
    End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr hxB, hx0⟩
  by_cases hz : β = 0
  · have : Nontrivial (r → K) := ⟨⟨_, _, hx0⟩⟩
    obtain ⟨α,ha⟩ := End.exists_eigenvalue (toLin' A)
    refine ⟨α,β,ha,hb',?_⟩
    rw [hz, zero_smul] at hxAB
    rw [hz, mul_zero, (smul_eq_zero.mp hxAB.symm).resolve_right hx0]
  refine ⟨μ / β, β, End.hasEigenvalue_of_hasEigenvector
    ⟨End.mem_eigenspace_iff.mpr ?_, hx0⟩, hb', div_mul_cancel₀ _ hz⟩
  rw [div_eq_inv_mul, mul_smul, ← hxAB, inv_smul_smul₀ hz]

open IntermediateField in
lemma degree_mul [Algebra K L] {x y : L} (hx : IsIntegral K x) (hy : IsIntegral K y) :
    (minpoly K (x * y)).natDegree ≤ (minpoly K x).natDegree * (minpoly K y).natDegree := by
  rw [← adjoin.finrank (hx.mul hy), ← adjoin.finrank hx, ← adjoin.finrank hy]
  have := adjoin.finiteDimensional hx
  have := adjoin.finiteDimensional hy
  have h : K⟮x * y⟯ ≤ K⟮x⟯ ⊔ K⟮y⟯ := by
    rw [adjoin_simple_le_iff]
    exact mul_mem (adjoin_simple_le_iff.mp le_sup_left)
      (adjoin_simple_le_iff.mp le_sup_right)
  exact le_trans
    (LinearMap.finrank_le_finrank_of_injective (f := (inclusion h).toLinearMap) (inclusion h).injective)
    (finrank_sup_le ..)

lemma degree_top (B : Type*) [Field B] [Algebra K B] [Algebra K L]
    [Algebra B L] [IsScalarTower K B L] {x : L} (hx : IsIntegral K x) :
    (minpoly B x).natDegree ≤ (minpoly K x).natDegree := by
  rw [← natDegree_map (f := algebraMap K B)]
  refine natDegree_le_of_dvd (minpoly.dvd B x ?_) ((minpoly.monic hx).map _).ne_zero
  rw [aeval_map_algebraMap, minpoly.aeval]

lemma degree_root_matrix [Algebra K L] (A : Matrix r r K) {α : L}
    (h : (A.map (algebraMap K L)).charpoly.IsRoot α) :
    IsIntegral K α ∧ (minpoly K α).natDegree ≤ Fintype.card r := by
  rw [charpoly_map, IsRoot.def, eval_map_algebraMap] at h
  refine ⟨⟨_, A.charpoly_monic, h⟩, ?_⟩
  rw [← charpoly_natDegree_eq_dim A]
  exact natDegree_le_of_dvd (minpoly.dvd _ _ h) A.charpoly_monic.ne_zero

lemma charpoly_eq_of_mult [IsAlgClosed K] (A B : Matrix r r K)
    (h : ∀ α, A.charpoly.IsRoot α →
      A.charpoly.rootMultiplicity α ≤ B.charpoly.rootMultiplicity α) :
    A.charpoly = B.charpoly := by
  classical
  have ha := IsAlgClosed.splits A.charpoly
  have hb := IsAlgClosed.splits B.charpoly
  have he : A.charpoly.roots = B.charpoly.roots := by
    apply Multiset.eq_of_le_of_card_le
    · rw [Multiset.le_iff_count]
      intro α
      rw [count_roots, count_roots]
      by_cases hr : A.charpoly.IsRoot α
      · exact h α hr
      rw [rootMultiplicity_eq_zero hr]; exact Nat.zero_le _
    · rw [← ha.natDegree_eq_card_roots, ← hb.natDegree_eq_card_roots,
        charpoly_natDegree_eq_dim, charpoly_natDegree_eq_dim]
  rw [ha.eq_prod_roots_of_monic A.charpoly_monic, he,
    ← hb.eq_prod_roots_of_monic B.charpoly_monic]

/-! ## Slot polynomials

We use `T × Fin s → K` as the measurement space consisting of `s`
copies of `T → K`. A point in it is interpreted as a polynomial of
degree less than `s`. We develop the coordinate change around a scalar
`α` and the Taylor formula at a matrix, as needed for spectral
projections. -/

variable {T : Type*} {s : ℕ}

/-- The coordinate in slot `i`. -/
def lane (i : Fin s) : (T × Fin s → K) →ₗ[K] (T → K) :=
  LinearMap.funLeft K K (fun t => (t, i))

lemma lane_ext {x y : T × Fin s → K} (h : ∀ i, lane i x = lane i y) : x = y :=
  funext fun (t,i) => congrFun (h i) t

/-- A scalar polynomial times a fixed vector. -/
def parcel (s : ℕ) (p : K[X]) : (T → K) →ₗ[K] (T × Fin s → K) where
  toFun v ti := p.coeff ti.2.val * v ti.1
  map_add' x y := by ext; exact mul_add ..
  map_smul' c x := by ext; exact mul_left_comm ..

lemma lane_parcel (p : K[X]) (v : T → K) (i : Fin s) :
    lane i (parcel s p v) = p.coeff i.val • v := rfl

lemma map_parcel (j : K →+* L) (p : K[X]) (v : T → K) :
    j ∘ parcel s p v = parcel s (p.map j) (j ∘ v) := by
  ext
  change j (_ * _) = (_ : L[X]).coeff _ * j _
  rw [coeff_map, map_mul]

def trow (α : K) (j : ℕ) : (T × Fin s → K) →ₗ[K] T → K :=
  ∑ i : Fin s, (taylor α (X ^ i.val)).coeff j • lane i

lemma trow_apply (α : K) (j : ℕ) (x : T × Fin s → K) :
    trow α j x = ∑ i : Fin s, (taylor α (X ^ i.val)).coeff j • lane i x := by
  simp [trow, LinearMap.sum_apply]

lemma trow_parcel (α : K) (j : ℕ) {p : K[X]} (hp : p.natDegree < s) (v : T → K) :
    trow α j (parcel s p v) = (taylor α p).coeff j • v := by
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow' hp]
  rw [trow_apply, map_sum, ← Fin.sum_univ_eq_sum_range, finsetSum_coeff, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lane_parcel, taylor_mul, taylor_C, coeff_C_mul, smul_smul, mul_comm]

lemma map_trow (κ : K →+* L) (α : K) (j : ℕ) (x : T × Fin s → K) :
    κ ∘ trow α j x = trow (κ α) j (κ ∘ x) := by
  ext
  simp only [Function.comp_apply, trow_apply, Finset.sum_apply, map_sum, Pi.smul_apply,
    smul_eq_mul, map_mul, ← coeff_map, map_taylor, Polynomial.map_pow, Polynomial.map_X]
  rfl

/-- Truncated Taylor expansion in the small system. -/
def thead [Fintype T] (α : K) (H : Matrix r T K) (n : ℕ) :
    (T × Fin s → K) →ₗ[K] r × Fin n → K :=
  LinearMap.pi fun (i,j) => LinearMap.proj i ∘ₗ H.mulVecLin ∘ₗ trow α j.val

omit [Fintype r] [DecidableEq r] in
lemma lane_thead [Fintype T] (α : K) (H : Matrix r T K) {n : ℕ}
    (x : T × Fin s → K) (i : Fin n) :
    lane i (thead α H n x) = H *ᵥ trow α i.val x := rfl

def centered (α : K) (i : Fin s) : (T → K) →ₗ[K] T × Fin s → K :=
  parcel s ((X - C α) ^ i.val)

lemma trow_centered (α : K) (i j : Fin s) (v : T → K) :
    trow α i.val (centered α j v) = if i = j then v else 0 := by
  rw [centered, trow_parcel α _ (by simp), taylor_pow]
  simp [coeff_X_pow, Fin.ext_iff]

lemma trow_centered_sum (α : K) (v : Fin s → T → K) (i : Fin s) :
    trow α i.val (∑ j, centered α j (v j)) = v i := by
  simp [trow_centered]

omit [Fintype r] [DecidableEq r] in
lemma surjective_thead [Fintype T] (α : K) {H : Matrix r T K} (hh : Function.Surjective H.mulVec)
    {n : ℕ} (hn : n ≤ s) :
    Function.Surjective (thead (s := s) α H n) := by
  intro y
  choose v hv using fun i : Fin n => hh (lane i y)
  let w (i : Fin s) := if h : i.val < n then v ⟨i.val,h⟩ else 0
  refine ⟨∑ i, centered α i (w i), lane_ext fun i => ?_⟩
  rw [lane_thead, ← Fin.val_castLE hn, trow_centered_sum α w (i.castLE hn)]
  simpa [w] using hv i

lemma centered_sum_trow [Fintype T] (α : K) (x : T × Fin s → K) :
    ∑ j : Fin s, centered α j (trow α j.val x) = x := by
  classical
  have hs := surjective_thead α (H := (1 : Matrix T T K))
    (fun y => ⟨y, one_mulVec y⟩) (le_refl s)
  apply LinearMap.injective_iff_surjective.mpr hs
  apply lane_ext
  intro i
  rw [lane_thead, lane_thead, trow_centered_sum]

variable [Fintype T]

omit [Fintype r] [DecidableEq r] in
lemma comp_mv (κ : K →+* L) (M : Matrix r T K) (x : T → K) :
    κ ∘ (M *ᵥ x) = M.map κ *ᵥ (κ ∘ x) :=
  funext fun _ => κ.map_mulVec ..

omit [Fintype r] [DecidableEq r] in
lemma map_thead (κ : K →+* L) (α : K) (H : Matrix r T K) (n : ℕ) (x : T × Fin s → K) :
    κ ∘ thead α H n x = thead (κ α) (H.map κ) n (κ ∘ x) := by
  apply lane_ext
  intro i
  change κ ∘ lane i (thead α H n x) = _
  rw [lane_thead, lane_thead, comp_mv, map_trow]

/-- Evaluate the polynomial `H x` at a matrix `A`. -/
def laneEval (A : Matrix r r K) (H : Matrix r T K) :
    (T × Fin s → K) →ₗ[K] r → K :=
  ∑ i : Fin s, (A ^ i.val).mulVecLin ∘ₗ H.mulVecLin ∘ₗ lane i

lemma laneEval_apply (A : Matrix r r K) (H : Matrix r T K) (x : T × Fin s → K) :
    laneEval A H x = ∑ i : Fin s, (A ^ i.val) *ᵥ H *ᵥ lane i x := by
  simp [laneEval, LinearMap.sum_apply]

lemma laneEval_parcel (A : Matrix r r K) (H : Matrix r T K)
    {p : K[X]} (hp : p.natDegree < s) (v : T → K) :
    laneEval A H (parcel s p v) = aeval A p *ᵥ H *ᵥ v := by
  rw [laneEval_apply, aeval_eq_sum_range' hp, ← Fin.sum_univ_eq_sum_range, sum_mulVec]
  simp only [lane_parcel, mulVec_smul, smul_mulVec]

lemma laneEval_centered (A : Matrix r r K) (H : Matrix r T K) (α : K)
    (i : Fin s) (v : T → K) :
    laneEval A H (centered α i v) = ((A - α • 1) ^ i.val) *ᵥ H *ᵥ v := by
  rw [centered, laneEval_parcel _ _ (by simp), map_pow, map_sub, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one]

/-- Collapse: vanishing Taylor coefficients cost eigenvalue multiplicity. -/
lemma laneEval_mem_range (A : Matrix r r K) (H : Matrix r T K) (α : K)
    (n : ℕ) (x : T × Fin s → K) (hz : thead α H n x = 0) :
    laneEval A H x ∈ ((A - α • 1) ^ n).mulVecLin.range := by
  rw [← centered_sum_trow α x, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [laneEval_centered]
  by_cases hi : i.val < n
  · have he : H *ᵥ trow α i.val x = 0 := congrArg (lane (⟨i.val,hi⟩ : Fin n)) hz
    rw [he, mulVec_zero]; exact Submodule.zero_mem _
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (not_lt.mp hi)
  rw [hj, pow_add, ← mulVec_mulVec]
  exact ⟨_, rfl⟩

lemma map_laneEval (κ : K →+* L) (A : Matrix r r K) (H : Matrix r T K)
    (x : T × Fin s → K) :
    κ ∘ laneEval A H x = laneEval (A.map κ) (H.map κ) (κ ∘ x) := by
  rw [laneEval_apply, laneEval_apply]
  ext
  rw [Function.comp_apply, Finset.sum_apply, map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Function.comp_apply (f := κ), comp_mv, comp_mv, Matrix.map_pow]
  rfl

/-! ## Some linear algebra and scalar extension -/

section
variable {n m u : Type*} [Fintype n] [Fintype m] [Fintype u]

omit [Fintype m] in
lemma range_le_cols {S : Submodule K (m → K)} (A : Matrix m n K) :
    A.mulVecLin.range ≤ S ↔ ∀ j, A.col j ∈ S := by
  rw [range_mulVecLin, Submodule.span_le, Set.range_subset_iff]
  rfl

omit [Fintype m] in
lemma col_mem_range (A : Matrix m n K) (j : n) :
    A.col j ∈ A.mulVecLin.range :=
  (range_le_cols A).mp le_rfl j

omit [Fintype m] in
lemma factor_of_range {A : Matrix m n K} {B : Matrix m u K}
    (h : A.mulVecLin.range ≤ B.mulVecLin.range) :
    ∃ C : Matrix u n K, A = B * C := by
  have : ∀ j, ∃ x, B *ᵥ x = A.col j := (range_le_cols A).mp h
  choose x hx using this
  refine ⟨of (fun i j => x j i), ?_⟩
  ext i j
  exact congrFun (hx j).symm i

lemma exists_range (S : Submodule K (m → K)) (h : finrank K S ≤ Fintype.card n) :
    ∃ A : Matrix m n K, A.mulVecLin.range = S := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (finrank K S)) ≤ Fintype.card n by simpa using h)
  let f := LinearMap.funLeft K K e
  have hf : Function.Surjective f := e.injective.surjective_comp_right
  let g := (finBasis K S).equivFun.symm
  classical
  refine ⟨LinearMap.toMatrix' (S.subtype ∘ₗ g.toLinearMap ∘ₗ f), ?_⟩
  change LinearMap.range (toLin' _) = _
  rw [toLin'_toMatrix', LinearMap.range_comp,
    LinearMap.range_eq_top.mpr (show Function.Surjective (g.toLinearMap ∘ₗ f) from g.surjective.comp hf)]
  simp

/-- Extend a matrix to a spanning set. -/
lemma extend_range (A : Matrix m n K) (S : Submodule K (m → K))
    (hA : A.mulVecLin.range ≤ S) (h : finrank K S ≤ A.rank + Fintype.card u) :
    ∃ B : Matrix m u K, (A.fromCols B).mulVecLin.range = S := by
  obtain ⟨S',hdis,hsup⟩ := IsModularLattice.exists_disjoint_and_sup_eq hA
  obtain ⟨B,hB⟩ := exists_range S' (show finrank K S' ≤ Fintype.card u by
    have hd := Submodule.finrank_sup_add_finrank_inf_eq A.mulVecLin.range S'
    rw [hsup, hdis.eq_bot, finrank_bot] at hd
    rw [rank] at h
    omega)
  exact ⟨B, by rw [range_fromCols, hB, hsup]⟩

omit [Fintype m] in
lemma map_toMatrix [DecidableEq n] (κ : K →+* L) {f : (n → K) →ₗ[K] m → K}
    {g : (n → L) →ₗ[L] m → L} (h : ∀ x, κ ∘ f x = g (κ ∘ x)) :
    (LinearMap.toMatrix' f).map κ = LinearMap.toMatrix' g := by
  ext i j
  have hs : κ ∘ (Pi.single j (1 : K)) = Pi.single j 1 := by
    ext k; simp [Pi.single_apply, apply_ite κ]
  rw [map_apply, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply, ← hs, ← h]
  rfl

lemma finrank_range_map (κ : K →+* L) (f : (n → K) →ₗ[K] m → K)
    (g : (n → L) →ₗ[L] m → L) (h : ∀ x, κ ∘ f x = g (κ ∘ x)) :
    finrank L g.range = finrank K f.range := by
  classical
  have hm := map_toMatrix κ h
  rw [← toLin'_toMatrix' g, ← toLin'_toMatrix' f, ← hm]
  exact rank_map ..

lemma range_eq_ker_map (κ : K →+* L)
    {A : Matrix m n K} {f : (m → K) →ₗ[K] u → K}
    {g : (m → L) →ₗ[L] u → L}
    (hg : ∀ x, κ ∘ f x = g (κ ∘ x))
    (h : A.mulVecLin.range = f.ker) :
    (A.map κ).mulVecLin.range = g.ker := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [range_le_cols]
    intro j
    rw [LinearMap.mem_ker, col_map, ← hg]
    rw [LinearMap.mem_ker.mp ((range_le_cols A).mp h.le j)]
    ext; exact map_zero _
  · change (A.map κ).rank = _
    rw [rank_map, rank, h]
    have hf := f.finrank_range_add_finrank_ker
    have hg' := g.finrank_range_add_finrank_ker
    rw [finrank_range_map κ f g hg, finrank_pi] at hg'
    rw [finrank_pi] at hf
    omega

/-- Factor `B` through an augmentation of `A` by `d` columns. -/
lemma augment_of_rank (A : Matrix m n K) (B : Matrix m u K) (d : ℕ)
    (h : (A.fromCols B).rank ≤ A.rank + d) :
    ∃ (Y : Matrix m (Fin d) K) (L : Matrix (n ⊕ Fin d) u K), B = A.fromCols Y * L := by
  obtain ⟨Y,hY⟩ := extend_range (u := Fin d) A (A.fromCols B).mulVecLin.range
    (by rw [range_fromCols]; exact le_sup_left)
    (by rw [Fintype.card_fin]; exact h)
  refine ⟨Y, factor_of_range ?_⟩
  rw [hY, range_fromCols]
  exact le_sup_right

lemma rank_fromCols_map (A : Matrix m n K) (B : Matrix m u K) (κ : K →+* L) :
    ((A.map κ).fromCols (B.map κ)).rank = (A.fromCols B).rank := by
  rw [← fromCols_map, rank_map]

omit [Fintype m] in
lemma range_eq_of_scaling (A : Matrix m n K) {c : K} (hc : c ≠ 0) :
    (c • A).mulVecLin.range = A.mulVecLin.range := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨c • x, ?_⟩
    simp
  · rintro ⟨x,rfl⟩
    refine ⟨c⁻¹ • x, ?_⟩
    simp [hc]

lemma bound_rank_fromCols (A : Matrix m n K) (B : Matrix m u K)
    (f : (m → K) →ₗ[K] r → K) (hf : Function.Surjective f)
    (C : Matrix r r K) (μ : K)
    (ha : A.mulVecLin.range ≤ f.ker)
    (hb : B.mulVecLin.range.map f ≤ ((C - μ • 1) ^ Fintype.card r).mulVecLin.range) :
    (A.fromCols B).rank + C.charpoly.rootMultiplicity μ ≤ Fintype.card m := by
  let U := (A.fromCols B).mulVecLin.range
  change finrank K U + _ ≤ _
  rw [← f.finrank_map_add_finrank_inf_ker U]
  have hker := Submodule.finrank_mono (inf_le_right (a := U) (b := f.ker))
  have him : finrank K (U.map f) ≤ ((C - μ • 1) ^ Fintype.card r).rank := by
    apply Submodule.finrank_mono
    unfold U
    rw [range_fromCols, Submodule.map_sup]
    refine sup_le ?_ hb
    rintro _ ⟨x,hx,rfl⟩
    rw [LinearMap.mem_ker.mp (ha hx)]
    exact Submodule.zero_mem _
  have hd := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf, finrank_top, finrank_pi, finrank_pi] at hd
  have hr := rank_shift C μ
  omega

end

/-! ## Generating polynomial parcels -/

variable {n : ℕ}

def lowCoeffs (n : ℕ) : K[X] →ₗ[K] Fin n → K :=
  LinearMap.pi fun i => lcoeff K i.val

def packed : (Fin n → K) →ₗ[K] K[X] :=
  (degreeLT K n).subtype ∘ₗ (degreeLTEquiv K n).symm.toLinearMap

lemma packed_injective : Function.Injective (packed (K := K) (n := n)) :=
  Subtype.val_injective.comp (degreeLTEquiv K n).symm.injective

lemma packed_lowCoeffs {p : K[X]} (hp : p.natDegree < n) :
    packed (lowCoeffs n p) = p :=
  congrArg Subtype.val ((degreeLTEquiv K n).symm_apply_apply
    ⟨p, mem_degreeLT.mpr (degree_le_natDegree.trans_lt (by exact_mod_cast hp))⟩)

lemma lowCoeffs_packed (v : Fin n → K) :
    lowCoeffs n (packed v) = v :=
  (degreeLTEquiv K n).apply_symm_apply _

lemma packed_natDegree (hn : 0 < n) (v : Fin n → K) : (packed v).natDegree < n := by
  by_cases hv : packed v = 0
  · simpa [hv]
  rw [natDegree_lt_iff_degree_lt hv]
  exact mem_degreeLT.mp ((degreeLTEquiv K n).symm v).property

lemma map_packed (hn : 0 < n) (κ : K →+* L) (v : Fin n → K) :
    (packed v).map κ = packed (κ ∘ v) := by
  have hr := packed_lowCoeffs (show ((packed v).map κ).natDegree < n from
    by simpa using packed_natDegree hn v)
  rw [← hr]
  congr 1
  ext i
  change ((packed v).map κ).coeff _ = _
  rw [coeff_map]
  exact congrArg κ (congrFun (lowCoeffs_packed v) i)

lemma packed_aeval_injective [Algebra K L] {α : L} (ha : IsIntegral K α)
    (hn : n = (minpoly K α).natDegree) :
    Function.Injective (fun v : Fin n → K => aeval α (packed v)) := by
  intro x y hxy
  apply packed_injective
  rw [← sub_eq_zero, ← map_sub]
  by_contra h
  have hd : minpoly K α ∣ packed (x-y) := minpoly.dvd _ _ (by
    rw [map_sub, map_sub, sub_eq_zero]; exact hxy)
  have := natDegree_le_of_dvd hd h
  rw [← hn] at this
  exact (packed_natDegree (by rw [hn]; exact minpoly.natDegree_pos ha) _).not_ge this

/-- Generate a polynomial parcel, as a linear function of the input
(small vector of coefficients). -/
def spawn (s n : ℕ) (p : K[X]) (v : T → K) :
    (Fin n → K) →ₗ[K] (T × Fin s → K) where
  toFun x := parcel s (p * packed x) v
  map_add' x y := lane_ext fun i => by
    simp only [map_add, lane_parcel, mul_add, coeff_add, add_smul]
  map_smul' c x := lane_ext fun i => by
    simp only [RingHom.id_apply, map_smul, lane_parcel, mul_smul_comm, Polynomial.coeff_smul]
    exact smul_assoc ..

omit [Fintype T] in
lemma map_spawn (κ : K →+* L) (p : K[X]) (v : T → K) (hn : 0 < n) (x : Fin n → K) :
    κ ∘ spawn s n p v x = spawn s n (p.map κ) (κ ∘ v) (κ ∘ x) := by
  change _ ∘ parcel _ _ _ = parcel _ _ _
  rw [map_parcel, Polynomial.map_mul, map_packed hn]

lemma taylor_pow_mul {p : K[X]} {α : K} (hp : p.IsRoot α) (q : K[X])
    {i j : ℕ} (h : i ≤ j) :
    (taylor α (p ^ j * q)).coeff i =
      if i = j then (eval α (derivative p)) ^ j * eval α q else 0 := by
  have hd : X ∣ taylor α p := X_dvd_iff.mpr ((taylor_coeff_zero ..).trans hp.eq_zero)
  obtain ⟨u,hu⟩ := hd
  rw [taylor_mul, taylor_pow, ← taylor_coeff_one, hu, mul_pow, mul_assoc, coeff_X_pow_mul']
  rcases h.eq_or_lt with rfl|h'
  · rw [ite_eq_left le_rfl, ite_eq_left rfl, tsub_self, ← constantCoeff_apply,
      map_mul, map_pow, constantCoeff_apply, constantCoeff_apply,
      taylor_coeff_zero, coeff_X_mul]
  rw [ite_eq_right h'.not_ge, ite_eq_right h'.ne]

omit [Fintype T] in
lemma trow_spawn {p : K[X]} {α : K} (hp : p.IsRoot α)
    {i j : ℕ} (h : i ≤ j) (v : T → K)
    (hn : 0 < n) (hs : j * p.natDegree + n ≤ s) (x : Fin n → K) :
    trow α i (spawn s n (p ^ j) v x) =
      (if i = j then (eval α (derivative p)) ^ j * eval α (packed x) else 0) • v := by
  have hd : (p ^ j * packed x).natDegree < s := by
    refine lt_of_lt_of_le (natDegree_mul_le.trans_lt ?_) hs
    rw [natDegree_pow]
    exact Nat.add_lt_add_left (packed_natDegree hn x) _
  rw [← taylor_pow_mul hp _ h]
  exact trow_parcel _ _ hd v

/-- There is a space of scalar polynomials, divisible by `g` and
with injective evaluation, of dimension the degree of `α`. -/
lemma exists_scalar_map [Algebra K L] {α : L} (ha : IsIntegral K α)
    {g : K[X]} (hg : aeval α g ≠ 0)
    {d : ℕ} (hd : d = (minpoly K α).natDegree) (hn : g.natDegree + d ≤ n) :
    ∃ f : (Fin d → K) →ₗ[K] (Fin n → K), (∀ x, g ∣ packed (f x)) ∧
      Function.Injective (fun x => aeval α (packed (f x))) := by
  let f : (Fin d → K) →ₗ[K] (Fin n → K) :=
    lowCoeffs n ∘ₗ LinearMap.mulLeft K g ∘ₗ packed
  have hf (x) : packed (f x) = g * packed x :=
    packed_lowCoeffs (lt_of_lt_of_le (natDegree_mul_le.trans_lt
      (Nat.add_lt_add_left (packed_natDegree (by rw [hd]; exact minpoly.natDegree_pos ha) x) _)) hn)
  refine ⟨f, fun x => ⟨_, hf x⟩, ?_⟩
  intro x y h
  simp only [hf, map_mul] at h
  exact packed_aeval_injective ha hd (mul_left_cancel₀ hg h)

end OAI.NumberTheory.Transcendence.MumfordTate.F

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Flags.Pivot
section

/-!
# Filtered pivoting over a valuation ring

Induce a frame along an injection or a surjection. The frame is defined over
the ring. A compatible splitting up to a nonzero scalar gives generic strictness.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Flags

open Matrix Specialization

variable {R m n : Type*}
variable [CommRing R] [Fintype m] [Fintype n]
variable [DecidableEq n]

namespace Pivot

/-! The raw version takes an injective matrix into an m-space
graded by `d`, and orders those degrees via an arbitrary `key`
(so we can reverse it for the dual argument). We multiply on
the right by an invertible matrix, assigning a degree to each
resultant column. Pivot at a row of MINIMAL key, choosing an
entry that divides the whole (remaining) row.
-/

structure Done (d : m → ℕ) (key : ℕ → ℤ) (s : Finset n)
    (B : Matrix m n R) (e : n → ℕ) (L : Matrix n m R) (c : R) : Prop where
  ne : c ≠ 0
  forward : ∀ {i j}, j ∈ s → key (d i) < key (e j) → B i j = 0
  backward : ∀ {j i}, key (e j) < key (d i) → L j i = 0
  pending : ∀ {j i}, j ∉ s → L j i = 0
  split : L * B = diagonal (fun j => if j ∈ s then c else 0)

omit [Fintype m] in
/-- Clear a pivot row. -/
lemma clear
    (B : Matrix m n R) (s : Finset n) (p : m) (j : n) (hj : j ∉ s)
    (hd : ∀ k ∉ s, B p j ∣ B p k) :
    ∃ U : GL n R,
      (∀ k ∈ s, ∀ i, (B * U.val) i k = B i k) ∧
      (∀ i, (B * U.val) i j = B i j) ∧
      (∀ k ∉ s, k ≠ j → (B * U.val) p k = 0) ∧
      (∀ i ∈ s, ∀ k, U.val i k = if i = k then 1 else 0) := by
  have aux (k : n) :
      ∃ a, (k ∈ s → a = 0) ∧ (k = j → a = 0) ∧
        (k ∉ s → k ≠ j → B p k = B p j * a) := by
    by_cases hk : k ∈ s
    · exact ⟨0, fun _ => rfl, fun _ => rfl, fun h => (h hk).elim⟩
    by_cases h : k = j
    · exact ⟨0, fun _ => rfl, fun _ => rfl, fun _ g => (g h).elim⟩
    obtain ⟨a, ha⟩ := hd k hk
    exact ⟨a, fun g => (hk g).elim, fun g => (h g).elim, fun _ _ => ha⟩
  choose a zero zero' mul using aux
  let T : Matrix n n R := of fun i k => if i = j then a k else 0
  have sq : T * T = 0 := by
    ext i k
    rw [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases h : l = j
    · simp [T, zero' l h]
    · simp [T, h]
  let U : GL n R := ⟨1 - T, 1 + T,
    by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add,
         Matrix.mul_one, sq, add_zero, add_sub_cancel_right],
    by rw [Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul,
         Matrix.one_mul, sq, add_zero, add_sub_cancel_right]⟩
  have act (i : m) (k : n) :
      (B * U.val) i k = B i k - B i j * a k := by
    rw [show U.val = 1 - T from rfl, Matrix.mul_sub, Matrix.mul_one,
      Matrix.sub_apply, Matrix.mul_apply]
    simp [T]
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · intro k hk i
    rw [act, zero k hk, mul_zero, sub_zero]
  · intro i
    rw [act, zero' j rfl, mul_zero, sub_zero]
  · intro k hk hj
    rw [act, ← mul k hk hj, sub_self]
  · intro i hi k
    have h : i ≠ j := by rintro rfl; contradiction
    rw [show U.val = 1 - T from rfl]
    simp [T, h, Matrix.one_apply]

variable {s : Finset n} {B : Matrix m n R}

lemma pick [Nontrivial R] (total : ∀ x y : R, x ∣ y ∨ y ∣ x)
    (d : m → ℕ) (key : ℕ → ℤ) (hs : ∃ j, j ∉ s)
    (mono : ∃ Q : Matrix n m R, Q * B = (1 : Matrix n n R)) :
    ∃ j ∉ s, ∃ p, B p j ≠ 0 ∧
      (∀ i, key (d i) < key (d p) → B i j = 0) ∧
      (∀ k ∉ s, B p j ∣ B p k) := by
  classical
  let X := Finset.univ.filter fun i => ∃ j ∉ s, B i j ≠ 0
  have hx : X.Nonempty := by
    obtain ⟨j, hj⟩ := hs
    obtain ⟨Q, hQ⟩ := mono
    obtain ⟨i, hi⟩ : ∃ i, B i j ≠ 0 := by
      by_contra! h
      have r : (Q * B) j j = 0 := by simp [Matrix.mul_apply, h]
      rw [hQ, one_apply_eq] at r
      exact one_ne_zero r
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj, hi⟩⟩
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image X (fun i => key (d i)) hx
  obtain ⟨_, j₀, hj₀, nz⟩ := Finset.mem_filter.mp hp
  let : LE R := ⟨(· ∣ ·)⟩
  let : IsTrans R (fun a b => b ≤ a) := ⟨fun _ _ _ h k => dvd_trans k h⟩
  obtain ⟨j, hj, hjmin⟩ := Finset.exists_minimalFor (fun j => B p j) sᶜ
    ⟨j₀, Finset.mem_compl.mpr hj₀⟩
  have hj' := Finset.mem_compl.mp hj
  have div (k : n) (hk : k ∉ s) : B p j ∣ B p k :=
    (total ..).elim id (hjmin (Finset.mem_compl.mpr hk))
  refine ⟨j, hj', p, ne_zero_of_dvd_ne_zero nz (div _ hj₀), ?_, div⟩
  intro i hi
  by_contra h
  exact not_le_of_gt hi (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj', h⟩))

variable {d : m → ℕ} {key : ℕ → ℤ} {e : n → ℕ} {L : Matrix n m R} {c : R}

/-- After clearing, read off a new coordinate for the generic
splitting. Project away the previously processed columns then
read at the pivot row. -/
lemma addPivot [IsDomain R]
    (ok : Done d key s B e L c)
    (j : n) (hj : j ∉ s) (p : m)
    (pivot : B p j ≠ 0)
    (low : ∀ i, key (d i) < key (d p) → B i j = 0)
    (cleared : ∀ k ∉ s, k ≠ j → B p k = 0) :
    ∃ e' L' c', Done d key (insert j s) B e' L' c' := by
  classical
  let P : Matrix m m R := c • (1 : Matrix m m R) - B * L
  refine ⟨Function.update e j (d p), (B p j • L).updateRow j (P p),
    B p j * c, mul_ne_zero pivot ok.ne, ?_, ?_, ?_, ?_⟩
  · intro i k hk h
    by_cases hkj : k = j
    · subst k
      rw [Function.update_self] at h
      exact low i h
    rw [Function.update_of_ne hkj] at h
    exact ok.forward ((Finset.mem_insert.mp hk).resolve_left hkj) h
  · intro k i h
    by_cases hk : k = j
    · subst k
      rw [updateRow_self]
      rw [Function.update_self] at h
      have hpi : p ≠ i := by rintro rfl; exact lt_irrefl _ h
      have hp : (B * L) p i = 0 := by
        rw [Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro k _
        by_cases hk : k ∈ s
        · rcases lt_or_ge (key (d p)) (key (e k)) with h' | h'
          · rw [ok.forward hk h', zero_mul]
          · rw [ok.backward (lt_of_le_of_lt h' h), mul_zero]
        rw [ok.pending hk, mul_zero]
      simp [P, hpi, hp]
    rw [Function.update_of_ne hk] at h
    rw [updateRow_ne hk, Matrix.smul_apply, ok.backward h, smul_zero]
  · intro k i hk
    obtain ⟨hkj, hk'⟩ := not_or.mp (mt Finset.mem_insert.mpr hk)
    rw [updateRow_ne hkj, Matrix.smul_apply, ok.pending hk', smul_zero]
  · rw [updateRow_mul, Matrix.smul_mul, ok.split]
    ext k l
    by_cases hk : k = j
    · subst k
      rw [updateRow_self]
      change (P * B) p l = _
      dsimp only [P]
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc,
        ok.split, Matrix.sub_apply, Matrix.smul_apply, mul_diagonal,
        smul_eq_mul, diagonal_apply]
      by_cases hl : j = l
      · subst l
        simp [hj, mul_comm]
      rw [ite_eq_right hl]
      by_cases hls : l ∈ s
      · rw [ite_eq_left hls, mul_comm, sub_self]
      rw [cleared l hls (Ne.symm hl), mul_zero, zero_mul, sub_self]
    rw [updateRow_ne hk, Matrix.smul_apply, diagonal_apply, diagonal_apply]
    simp [hk]

variable [IsDomain R]

lemma step (total : ∀ x y : R, x ∣ y ∨ y ∣ x)
    (ok : Done d key s B e L c)
    (mono : ∃ Q : Matrix n m R, Q * B = 1) (hs : ∃ j, j ∉ s) :
    ∃ j ∉ s, ∃ U : GL n R, ∃ e' L' c',
      Done d key (insert j s) (B * U.val) e' L' c' := by
  obtain ⟨j, hj, p, pivot, low, divides⟩ := pick total d key hs mono
  obtain ⟨U, h1, h2, cleared, fix⟩ := clear B s p j hj divides
  have ok' : Done d key s (B * U.val) e L c := by
    refine ⟨ok.ne, ?_, @ok.backward, @ok.pending, ?_⟩
    · intro i k hk h
      rw [h1 k hk, ok.forward hk h]
    · rw [← Matrix.mul_assoc, ok.split]
      ext i k
      rw [diagonal_mul, diagonal_apply]
      by_cases hi : i ∈ s
      · rw [ite_eq_left hi, fix i hi]
        simp
      simp [hi]
  exact ⟨j, hj, U, addPivot ok' j hj p (by rwa [h2])
    (fun i h => by rw [h2, low i h]) cleared⟩

lemma mono (total : ∀ x y : R, x ∣ y ∨ y ∣ x)
    (d : m → ℕ) (key : ℕ → ℤ)
    (mono : ∃ Q : Matrix n m R, Q * B = 1) :
    ∃ (U : GL n R) (e : n → ℕ),
      ShiftGE (key ∘ d) (key ∘ e) 0 (B * U.val) ∧
        ∃ c : R, c ≠ 0 ∧ ∃ L : Matrix n m R,
          ShiftGE (key ∘ e) (key ∘ d) 0 L ∧
          L * (B * U.val) = c • (1 : Matrix n n R) := by
  classical
  let P (s : Finset n) : Prop := ∃ U : GL n R, ∃ e L c,
    Done d key s (B * U.val) e L c
  have init : P ∅ := by
    refine ⟨1, 0, 0, 1, one_ne_zero, ?_, ?_, ?_, ?_⟩
    · simp
    · intro j i h; rfl
    · intro j i h; rfl
    · simp
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter P) Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, init⟩⟩
  obtain ⟨_, U, e, L, c, ok⟩ := Finset.mem_filter.mp hs
  have all (j : n) : j ∈ s := by
    by_contra hj
    obtain ⟨Q, hQ⟩ := mono
    have hQ' : ((U⁻¹).val * Q) * (B * U.val) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQ, Matrix.one_mul, Units.inv_mul]
    obtain ⟨k, hk, V, e', L', c', ok'⟩ := step total ok ⟨_, hQ'⟩ ⟨j, hj⟩
    rw [Matrix.mul_assoc] at ok'
    have hp : P (insert k s) := ⟨U * V, e', L', c', ok'⟩
    have := hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
    rw [Finset.card_insert_of_notMem hk] at this
    exact Nat.not_succ_le_self _ this
  refine ⟨U, e, ?_, c, ok.ne, L, ?_, ?_⟩
  · intro i j h
    exact ok.forward (all j) (sub_neg.mp h)
  · intro i j h
    exact ok.backward (sub_neg.mp h)
  rw [ok.split]
  ext i j
  simp [diagonal_apply, all, Matrix.one_apply]

end Pivot

section

variable [DecidableEq m]
variable {F : Frame n R} {G : Frame m R} {M : Matrix m n R}

/-- Generic strictness. `true` for mono and `false` for epi. -/
def Strict (mono : Bool) (F : Frame n R) (G : Frame m R) (M : Matrix m n R) : Prop :=
  F.Arrow G M ∧ ∃ c : R, c ≠ 0 ∧ ∃ P, G.Arrow F P ∧
    if mono then P * M = c • (1 : Matrix n n R)
    else M * P = c • (1 : Matrix m m R)

lemma exists_strict_mono [IsDomain R] (total : ∀ x y : R, x ∣ y ∨ y ∣ x)
    (mono : ∃ Q : Matrix n m R, Q * M = 1) (G : Frame m R) :
    ∃ F, Strict true F G M := by
  obtain ⟨Q, hQ⟩ := mono
  have mono' : Q * G.mat * (G.coor * M) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc G.mat, G.mat_mul_coor, Matrix.one_mul, hQ]
  obtain ⟨U, e, hm, c, hc, L, hL, split⟩ :=
    Pivot.mono total G.degree (fun i => -(i : ℤ)) ⟨_, mono'⟩
  let F : Frame n R := ⟨e, U⟩
  refine ⟨F, hm, c, hc, F.mat * L * G.coor, ?_, ?_⟩
  · rw [Frame.Arrow, Frame.twist_untwist]
    exact hL
  · rw [ite_eq_left rfl]
    change L * F.Twist G M = _ at split
    rw [← Frame.untwist F F (_ * M), F.twist_mul G, Frame.twist_untwist,
      split, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, F.mat_mul_coor]

lemma exists_strict_epi [IsDomain R] (total : ∀ x y : R, x ∣ y ∨ y ∣ x)
    (epi : ∃ Q : Matrix n m R, M * Q = 1) (F : Frame n R) :
    ∃ G, Strict false F G M := by
  obtain ⟨Q, hQ⟩ := epi
  have mono : (F.coor * Q)ᵀ * (M * F.mat)ᵀ = 1 := by
    rw [← transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc F.mat,
      F.mat_mul_coor, Matrix.one_mul, hQ, transpose_one]
  obtain ⟨U, e, hm, c, hc, L, hL, split⟩ :=
    Pivot.mono total F.degree (fun i => (i : ℤ)) ⟨_, mono⟩
  let G : Frame m R := ⟨e, ⟨(U⁻¹).valᵀ, U.valᵀ,
    by rw [← transpose_mul, Units.mul_inv, transpose_one],
    by rw [← transpose_mul, Units.inv_mul, transpose_one]⟩⟩
  have twist : (F.Twist G M)ᵀ = (M * F.mat)ᵀ * U.val := by
    rw [Frame.Twist, show G.coor = U.valᵀ from rfl, Matrix.mul_assoc,
      transpose_mul, transpose_transpose]
  rw [← twist] at hm split
  have split' := congrArg Matrix.transpose split
  rw [transpose_mul, transpose_transpose, transpose_smul, transpose_one] at split'
  refine ⟨G, ?_, c, hc, F.mat * Lᵀ * G.coor, ?_, ?_⟩
  · intro i j h
    exact hm (i := j) (j := i) (sub_neg.mpr (neg_lt_neg_iff.mp (sub_neg.mp h)))
  · rw [Frame.Arrow, Frame.twist_untwist]
    intro i j h
    exact hL (i := j) (j := i) (sub_neg.mpr (neg_lt_neg_iff.mp (sub_neg.mp h)))
  · rw [ite_eq_right (by decide)]
    rw [← Frame.untwist G G (M * _), G.twist_mul F, Frame.twist_untwist,
      split', Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, G.mat_mul_coor]

variable {S : Type*} [CommRing S] {mono : Bool}

lemma twist_smul (c : R) :
    F.Twist G (c • M) = c • F.Twist G M := by
  rw [Frame.Twist, Matrix.mul_smul, Matrix.smul_mul]; rfl

lemma arrow_smul (h : F.Arrow G M) (c : R) : F.Arrow G (c • M) := by
  rw [Frame.Arrow, twist_smul]
  exact h.smul c

lemma arrow_map (h : F.Arrow G M) (φ : R →+* S) :
    (F.map φ).Arrow (G.map φ) (M.map φ) := by
  rw [Frame.Arrow, ← Frame.map_twist]
  exact h.map' φ (map_zero φ)

lemma Strict.map (h : Strict mono F G M) (φ : R →+* S)
    (inj : Function.Injective φ) :
    Strict mono (F.map φ) (G.map φ) (M.map φ) := by
  obtain ⟨h, c, hc, P, hP, split⟩ := h
  refine ⟨arrow_map h φ, φ c, by simpa using inj.ne hc, P.map φ, arrow_map hP φ, ?_⟩
  split_ifs at split ⊢ <;>
    rw [← Matrix.map_mul, split,
      Matrix.map_smulₛₗ φ φ c (map_mul φ c),
      Matrix.map_one φ (map_zero φ) (map_one φ)]

lemma exists_surj {M : Matrix m n ℂ}
    (epi : ∃ Q : Matrix n m ℂ, M * Q = 1)
    (F : Frame n ℂ) :
    ∃ G, F.Surj G M := by
  have total (x y : ℂ) : x ∣ y ∨ y ∣ x := by
    by_cases hx : x = 0
    · simp [hx]
    · exact .inl ((isUnit_iff_ne_zero.mpr hx).dvd)
  obtain ⟨G, h, c, hc, P, hP, split⟩ := exists_strict_epi total epi F
  refine ⟨G, h, c⁻¹ • P, arrow_smul hP _, ?_⟩
  rw [ite_eq_right (by decide)] at split
  rw [Matrix.mul_smul, split, smul_smul, inv_mul_cancel₀ hc, one_smul]

variable {d : ℕ} {v : n → R}

lemma arrow_mem (h : F.Arrow G M) (hv : F.Mem d v) :
    G.Mem d (M *ᵥ v) := by
  intro i hi
  rw [mulVec_mulVec,
    show G.coor * M = F.Twist G M * F.coor by
      rw [Frame.Twist, Matrix.mul_assoc _ F.mat, F.mat_mul_coor, Matrix.mul_one],
    ← mulVec_mulVec]
  apply Finset.sum_eq_zero
  intro j _
  change F.Twist G M i j * (F.coor *ᵥ v) j = 0
  rcases lt_or_ge d (F.degree j) with h' | h'
  · rw [hv j h', mul_zero]
  rw [h (i := i) (j := j) (by dsimp only; omega), zero_mul]

lemma mem_unscale [IsDomain R] {c : R} (hc : c ≠ 0)
    (h : F.Mem d (c • v)) : F.Mem d v := by
  intro i hi
  have e := h i hi
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left hc

lemma Strict.mem_mono [IsDomain R] (h : Strict true F G M)
    (hv : G.Mem d (M *ᵥ v)) :
    F.Mem d v := by
  obtain ⟨_, c, hc, P, hP, split⟩ := h
  have h := arrow_mem hP hv
  rw [ite_eq_left rfl] at split
  rw [mulVec_mulVec, split, smul_mulVec, one_mulVec] at h
  exact mem_unscale hc h

lemma Strict.mem_epi (h : Strict false F G M)
    {w : m → R} (hw : G.Mem d w) :
    ∃ c : R, c ≠ 0 ∧ ∃ v, F.Mem d v ∧ M *ᵥ v = c • w := by
  obtain ⟨_, c, hc, P, hP, split⟩ := h
  rw [ite_eq_right (by decide)] at split
  refine ⟨c, hc, _, arrow_mem hP hw, ?_⟩
  rw [mulVec_mulVec, split, smul_mulVec, one_mulVec]

lemma surj_mem (h : F.Surj G M)
    {w : m → R} (hw : G.Mem d w) :
    ∃ v, F.Mem d v ∧ M *ᵥ v = w := by
  obtain ⟨_, P, hP, split⟩ := h
  refine ⟨_, arrow_mem hP hw, ?_⟩
  rw [mulVec_mulVec, split, one_mulVec]

lemma mem_map (h : F.Mem d v) (φ : R →+* S) :
    (F.map φ).Mem d (φ ∘ v) := by
  intro i hi
  rw [Frame.coor_map, ← RingHom.map_mulVec, h i hi, map_zero]

lemma lift_mem (φ : R →+* S) (σ : S →+* R) (split : ∀ x, φ (σ x) = x)
    (w : n → S) (h : (F.map φ).Mem d w) :
    ∃ v, F.Mem d v ∧ φ ∘ v = w := by
  let x := σ ∘ ((F.map φ).coor *ᵥ w)
  refine ⟨F.mat *ᵥ x, ?_, ?_⟩
  · intro i hi
    rw [mulVec_mulVec, F.coor_mul_mat, one_mulVec]
    exact (congrArg σ (h i hi)).trans (map_zero σ)
  funext i
  have e : φ ∘ x = (F.map φ).coor *ᵥ w := funext fun i => split _
  rw [Function.comp_apply, RingHom.map_mulVec, e, ← Frame.mat_map,
    mulVec_mulVec, Frame.mat_mul_coor, one_mulVec]

/-- TravelEstimate a frame in new ambient coordinates (the coordinate system
presented by the second frame). -/
def inCoords (F A : Frame n R) : Frame n R where
  degree := F.degree
  basis := A.basis⁻¹ * F.basis

variable (A : Frame n R) (B : Frame m R)

lemma coords_mat : (inCoords F A).mat = A.coor * F.mat := rfl

lemma coords_coor : (inCoords F A).coor = F.coor * A.mat := rfl

lemma map_coords (φ : R →+* S) :
    (inCoords F A).map φ = inCoords (F.map φ) (A.map φ) := by
  refine Frame.ext rfl ?_
  apply Units.ext
  change ((inCoords F A).map φ).mat = (inCoords (F.map φ) (A.map φ)).mat
  rw [Frame.mat_map, coords_mat, coords_mat, Matrix.map_mul,
    Frame.mat_map, Frame.coor_map]

lemma coords_mem :
    (inCoords F A).Mem d v ↔ F.Mem d (A.mat *ᵥ v) := by
  simp only [Frame.Mem, coords_coor, mulVec_mulVec]
  rfl

lemma arrow_coords (h : F.Arrow G M) :
    (inCoords F A).Arrow (inCoords G B) (A.Twist B M) := by
  rw [Frame.Arrow, Frame.Twist, coords_mat, coords_coor,
    ← Matrix.mul_assoc, Matrix.mul_assoc G.coor, Matrix.mul_assoc G.coor,
    Frame.untwist]
  exact h

lemma Strict.coords (h : Strict mono F G M) :
    Strict mono (inCoords F A) (inCoords G B) (A.Twist B M) := by
  obtain ⟨h, c, hc, P, hP, split⟩ := h
  refine ⟨arrow_coords A B h, c, hc, B.Twist A P, arrow_coords B A hP, ?_⟩
  split_ifs at split ⊢ <;> rw [← Frame.twist_mul, split, twist_smul, Frame.twist_one]

lemma surj_coords (h : F.Surj G M) :
    (inCoords F A).Surj (inCoords G B) (A.Twist B M) := by
  obtain ⟨h, P, hP, split⟩ := h
  refine ⟨arrow_coords A B h, B.Twist A P, arrow_coords B A hP, ?_⟩
  rw [← Frame.twist_mul, split, Frame.twist_one]

end

end OAI.NumberTheory.Transcendence.Schanuel.Flags

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Profile
section

/-!
# Pairs of framed filtrations

A `Profile` consists of an active frame, a dormant frame and a weight on each coordinate.
Degree `d` represents filtration index `-d`, and weight `w` represents Tate weight `-2w`.
Integral maps preserve weights and respect both filtrations up to specified decay bounds. See
§§L2–4 of the Schanuel manuscript.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

open Filter Specialization

variable {ι : Type*} {u : Ultrafilter ι}

/-- Two framed filtrations with weights. -/
structure Profile (u : Ultrafilter ι) (I : Type*) [Fintype I] [DecidableEq I] where
  wt : I → ℕ
  act : Frame I (UltraGerm u ℂ)
  dorm : Frame I (UltraGerm u ℂ)

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (K S : LogScale u) -- scale, specialization scale

namespace Profile

/-- Tameness hypotheses on profiles. For a gated dormant frame we ask
it to respect weights, so it remains mild also in shifted coordinates.
Usually its degrees are the weights, but the variable-degree version
is convenient for final estimates. -/
structure Tame (N : ℕ) (X : Profile u I) : Prop where
  wt_le : ∀ i, X.wt i ≤ N
  act_le : ∀ i, X.act.degree i ≤ N
  dorm_le : ∀ i, X.dorm.degree i ≤ N
  act_mat : S.All .mild X.act.mat
  act_coor : S.All .mild X.act.coor
  dorm_mat : K.log.All .sub X.dorm.mat
  dorm_coor : K.log.All .sub X.dorm.coor
  dorm_gate : PreservesWeights X.wt X.wt X.dorm.mat

/-- Morphism condition on moving integral matrices.

The arrow is required to preserve weights (unsigned weight nondecreasing),
and to preserve each filtration (unsigned degree nonincreasing in frame
coordinates). But we allow tiny errors on filtration steps here to package
stability in the arrow rule. -/
structure Arrow (X : Profile u I) (Y : Profile u J) (M : Matrix J I (UltraGerm u ℤ)) : Prop where
  bound : K.log.All .sub M
  wt : PreservesWeights X.wt Y.wt M
  act : ∀ i j, X.act.degree j < Y.act.degree i →
    K.Tiny (X.act.Twist Y.act (M.map (glow u)) i j)
  dorm : ∀ i j, X.dorm.degree j < Y.dorm.degree i →
    S.Low (X.dorm.Twist Y.dorm (M.map (glow u)) i j)

/-- Morphism acting as a quotient. We ask for two different sections. -/
structure Surj (X : Profile u I) (Y : Profile u J) (M : Matrix J I (UltraGerm u ℤ)) : Prop
    extends Arrow K S X Y M where
  act_split : ∃ P : Matrix I J (UltraGerm u ℂ),
    M.map (glow u) * P = 1 ∧ S.All .mild P ∧ Y.act.Arrow X.act P
  dorm_split : ∃ P : Matrix I J (UltraGerm u ℂ),
    M.map (glow u) * P = 1 ∧ K.log.All .sub P ∧
      PreservesWeights Y.wt X.wt P ∧ Y.dorm.Arrow X.dorm P

/-- Morphism acting as a subspace. We ask for two different retractions. -/
structure Inj (X : Profile u I) (Y : Profile u J) (M : Matrix J I (UltraGerm u ℤ)) : Prop
    extends Arrow K S X Y M where
  act_split : ∃ P : Matrix I J (UltraGerm u ℂ),
    P * M.map (glow u) = 1 ∧ S.All .mild P ∧ Y.act.Arrow X.act P
  dorm_split : ∃ P : Matrix I J (UltraGerm u ℂ),
    P * M.map (glow u) = 1 ∧ K.log.All .sub P ∧
      PreservesWeights Y.wt X.wt P ∧ Y.dorm.Arrow X.dorm P

/-- Predicted degree statistic in the size formula, given an active length
function. The shift term enters positively because w ≥ 0 means a nonpositive
mixed Tate weight −2w. -/
def degreeSum (a : ℕ → ℝ) (X : Profile u I) : ℝ :=
  ∑ i, ((X.wt i : ℝ) - a (X.act.degree i) - ((X.dorm.degree i : ℝ) - a (X.dorm.degree i)))

variable {K S}
variable {X : Profile u I} {Y : Profile u J} {M : Matrix J I (UltraGerm u ℤ)}

lemma Arrow.strict (h : K.log.All .sub M) (hw : PreservesWeights X.wt Y.wt M)
    (ha : X.act.Arrow Y.act (M.map (glow u))) (hd : X.dorm.Arrow Y.dorm (M.map (glow u))) :
    Arrow K S X Y M where
  bound := h
  wt := hw
  act i j hij := by
    rw [ha (by beta_reduce; omega)]
    exact K.good_zero
  dorm i j hij := by
    rw [hd (by beta_reduce; omega)]
    exact S.good_zero

lemma Arrow.one : Arrow K S X X 1 :=
  Arrow.strict LogScale.All.sub_one ShiftGE.one
    (by
      unfold Frame.Arrow
      rw [Matrix.map_one _ (map_zero _) (map_one _), Frame.twist_one]
      exact ShiftGE.one)
    (by
      unfold Frame.Arrow
      rw [Matrix.map_one _ (map_zero _) (map_one _), Frame.twist_one]
      exact ShiftGE.one)

end Profile

/-- The specialization scale is properly between `log K` and `K`. -/
structure IntermediateScale : Prop where
  lower : ∀ c : ℝ, ∀ᶠ i in u, c * K.log.height i ≤ S.height i
  upper : ∀ c : ℝ, ∀ᶠ i in u, c * S.height i ≤ K.height i

variable {K S}

namespace Profile

/-- Sufficient condition for stability. -/
lemma Arrow.of_near (hs : IntermediateScale K S) {X Y : Profile u I} {N}
    (hY : Y.Tame K S N)
    (hw : X.wt = Y.wt) (ha : X.act.degree = Y.act.degree) (hd : X.dorm.degree = Y.dorm.degree)
    (ha' : K.All .tiny (X.act.mat - Y.act.mat)) (hd' : S.All .low (X.dorm.mat - Y.dorm.mat)) :
    X.Arrow K S Y 1 where
  bound := LogScale.All.sub_one
  wt := hw ▸ ShiftGE.one
  act i j hij := by
    rw [ha] at hij
    have h : K.All .mild Y.act.coor :=
      fun i j => ((hY.act_coor i j).stepUp hs.upper).toMild
    have h' := h.mul_tiny ha'
    rw [Matrix.mul_sub, Y.act.coor_mul_mat] at h'
    have ne : i ≠ j := by rintro rfl; exact lt_irrefl _ hij
    unfold Frame.Twist
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
    simpa only [Matrix.sub_apply, Matrix.one_apply_ne ne, sub_zero] using h' i j
  dorm i j hij := by
    rw [hd] at hij
    have h : S.All .sub Y.dorm.coor :=
      fun i j => (hY.dorm_coor i j).toMild.stepUp hs.lower
    have h' := h.mul_low hd'
    rw [Matrix.mul_sub, Y.dorm.coor_mul_mat] at h'
    have ne : i ≠ j := by rintro rfl; exact lt_irrefl _ hij
    unfold Frame.Twist
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
    simpa only [Matrix.sub_apply, Matrix.one_apply_ne ne, sub_zero] using h' i j

end Profile

/-- Sampling frames with fixed degree assignment. -/
def sampleFrame (u : Ultrafilter ι) (d : I → ℕ) (F : ι → Matrix.GeneralLinearGroup I ℂ) :
    Frame I (UltraGerm u ℂ) where
  degree := d
  basis :=
    ⟨matrixGerm u (fun i => (F i).val), matrixGerm u (fun i => ((F i)⁻¹).val),
      by rw [← matrixGerm_mul]; simpa only [← Units.val_mul, mul_inv_cancel, Units.val_one] using
        matrixGerm_one (I := I) (A := ℂ) u,
      by rw [← matrixGerm_mul]; simpa only [← Units.val_mul, inv_mul_cancel, Units.val_one] using
        matrixGerm_one (I := I) (A := ℂ) u⟩

lemma sampleFrame_const (F : Frame I ℂ) (u : Ultrafilter ι) :
    sampleFrame u F.degree (fun _ => F.basis) = F.map (constGerm u) := by
  rfl

lemma twist_sampleFrame (u : Ultrafilter ι)
    (d : I → ℕ) (F : ι → Matrix.GeneralLinearGroup I ℂ)
    (e : J → ℕ) (G : ι → Matrix.GeneralLinearGroup J ℂ)
    (M : ι → Matrix J I ℂ) :
    (sampleFrame u d F).Twist (sampleFrame u e G) (matrixGerm u M) =
      matrixGerm u (fun i => Frame.Twist ⟨d,F i⟩ ⟨e,G i⟩ (M i)) := by
  simp only [Frame.Twist, matrixGerm_mul]
  rfl

lemma arrow_sampleFrame (d : I → ℕ) (F : ι → Matrix.GeneralLinearGroup I ℂ)
    (e : J → ℕ) (G : ι → Matrix.GeneralLinearGroup J ℂ) (M : ι → Matrix J I ℂ)
    (h : ∀ᶠ i in u, Frame.Arrow ⟨d,F i⟩ ⟨e,G i⟩ (M i)) :
    (sampleFrame u d F).Arrow (sampleFrame u e G) (matrixGerm u M) := by
  intro i j hij
  rw [twist_sampleFrame]
  exact Germ.coe_eq.mpr (h.mono fun _ h => h hij)

/-- Sampling the framed flag over an arc. -/
def trail (u : Ultrafilter ι) (A : Arc I) (z : ι → ℂ) : Frame I (UltraGerm u ℂ) :=
  sampleFrame u A.degree (fun i => A.basis (z i))

lemma trail_const (A : Arc I) (z : ℂ) :
    trail u A (fun _ => z) = (A.atPt z).map (constGerm u) := sampleFrame_const (A.atPt z) u

lemma trail_mat (A : Arc I) (z : ι → ℂ) :
    (trail u A z).mat = matrixGerm u (A.mat ∘ z) := rfl

lemma trail_coor (A : Arc I) (z : ι → ℂ) :
    (trail u A z).coor = matrixGerm u (A.coor ∘ z) := rfl

lemma arrow_trail (A : Arc I) (B : Arc J) (z : ι → ℂ) (M : ι → Matrix J I ℂ)
    (h : ∀ᶠ i in u, (A.atPt (z i)).Arrow (B.atPt (z i)) (M i)) :
    (trail u A z).Arrow (trail u B z) (matrixGerm u M) :=
  arrow_sampleFrame _ _ _ _ _ h

end OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

namespace OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

open Filter Specialization

/-!
## Weight-respecting subpower splittings

One small descent point for measured flags: if an integral map of subpower
size admits a dormant splitting over complex germs respecting weights,
it also has an *integral* splitting respecting weights after clearing a
subpower denominator. We simply project the entries to the fraction field
of subpower integers by linearity and clear denominators.
-/

section Clear

/-- Simultaneous clearing of denominators for finite subsets. We do not
want any specific representative for the fraction field. -/
private lemma common_denominator {F : Type*} [Field F] (R : Subring F)
    (S : Set F) (hs : S.Finite) (h : S ⊆ Subfield.closure (R : Set F)) :
    ∃ c ∈ R, c ≠ (0 : F) ∧ ∀ x ∈ S, c * x ∈ R := by
  induction S, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, R.one_mem, one_ne_zero, by simp⟩
  | @insert x S _ _ ih =>
    obtain ⟨c, hc, hc', hc''⟩ := ih ((Set.subset_insert _ _).trans h)
    obtain ⟨d, hd, hd', hdx⟩ : ∃ d ∈ R, d ≠ (0 : F) ∧ d*x ∈ R := by
      have := h (Set.mem_insert x S)
      rw [SetLike.mem_coe, Subfield.mem_closure_iff, Subring.closure_eq] at this
      obtain ⟨a, ha, b, hb, rfl⟩ := this
      by_cases h : b = 0
      · exact ⟨1, R.one_mem, one_ne_zero, by simp [h]⟩
      · exact ⟨b, hb, h, by rwa [mul_div_cancel₀ _ h]⟩
    refine ⟨c*d, R.mul_mem hc hd, mul_ne_zero hc' hd', ?_⟩
    rintro y (rfl | hy)
    · rw [mul_assoc]
      exact R.mul_mem hc hdx
    · rw [mul_comm c d, mul_assoc]
      exact R.mul_mem hd (hc'' _ hy)

/-- Projection scaled to bring finitely many elements back to R. -/
private lemma project {F : Type*} [Field F] (R : Subring F)
    (S : Set F) (hs : S.Finite) :
    ∃ p : F →+ F, p 1 ∈ R ∧ p 1 ≠ 0 ∧
      (∀ x ∈ S, p x ∈ R) ∧ (∀ a ∈ R, ∀ x, p (a*x) = a * p x) := by
  let L := Subfield.closure (R : Set F)
  obtain ⟨q,hq⟩ := Module.Projective.exists_dual_eq_one L (show (1 : F) ≠ 0 from one_ne_zero)
  let f : F →+ F := L.subtype.toAddMonoidHom.comp q.toAddMonoidHom
  obtain ⟨c,hc,hc',hp⟩ := common_denominator R (f '' S) (hs.image _)
    (by rintro x ⟨y, -, rfl⟩; exact (q y).property)
  let p : F →+ F := c • f
  have h1 : p 1 = c := by
    change c * (q 1 : F) = c
    rw [hq, Subfield.coe_one, mul_one]
  refine ⟨p, h1 ▸ hc, h1 ▸ hc', fun x hx => hp (f x) ⟨_, hx, rfl⟩, fun a ha x => ?_⟩
  let a' : L := ⟨a, Subfield.subset_closure ha⟩
  change c * (q (a' • x) : F) = a * (c * (q x : F))
  rw [map_smul, smul_eq_mul, Subfield.coe_mul, mul_left_comm]

variable {R F : Type*} [CommRing R] [Field F]
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

private lemma split_int (f : R →+* F) (hf : Function.Injective f)
    (A : Matrix J I R) (B : Matrix I J F)
    (S : Subring R) (hA : ∀ i j, A i j ∈ S)
    (h : A.map f * B = 1) :
    ∃ c ∈ S, c ≠ (0 : R) ∧
      ∃ B' : Matrix I J R, A * B' = c • (1 : Matrix J J R) ∧
        (∀ i j, B' i j ∈ S) ∧ (∀ i j, B i j = 0 → B' i j = 0) := by
  obtain ⟨p,⟨c,hc,hcp⟩,hc',hp,hp'⟩ := project (S.map f)
    (Set.range (fun ij : I × J => B ij.1 ij.2)) (Set.finite_range _)
  have (i : I) (j : J) : ∃ y ∈ S, f y = p (B i j) :=
    hp _ ⟨(i,j),rfl⟩
  choose B' hB' hB using this
  refine ⟨c,hc,by rintro rfl; exact hc' (hcp.symm.trans f.map_zero), Matrix.of B', ?_, hB', ?_⟩
  · ext i j
    apply hf
    calc
      _ = p ((A.map f * B) i j) := by
        rw [Matrix.mul_apply, Matrix.mul_apply, map_sum, map_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Matrix.map_apply, map_mul, Matrix.of_apply, hB, hp' _ ⟨_,hA i k,rfl⟩]
      _ = _ := by
        rw [h, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.one_apply]
        split
        · rw [mul_one, hcp]
        · rw [mul_zero, map_zero, map_zero]
  · intro i j hij
    apply hf
    rw [Matrix.of_apply, hB, hij, map_zero, map_zero]

end Clear

variable {ι : Type*} {u : Ultrafilter ι}

lemma glow_injective (u : Ultrafilter ι) : Function.Injective (glow u) := by
  intro x y h
  induction x using Germ.inductionOn
  induction y using Germ.inductionOn
  exact Germ.coe_eq.mpr ((Germ.coe_eq.mp h).mono (fun _ e => Int.cast_injective (α := ℂ) e))

namespace Profile

variable {K S : LogScale u}
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {X : Profile u I} {Y : Profile u J} {M : Matrix J I (UltraGerm u ℤ)}

lemma Surj.integral_split (h : X.Surj K S Y M) :
    ∃ c : UltraGerm u ℤ, K.log.Sub c ∧ c ≠ 0 ∧
      ∃ P : Matrix I J (UltraGerm u ℤ), M * P = c • (1 : Matrix J J (UltraGerm u ℤ)) ∧
        K.log.All .sub P ∧ PreservesWeights Y.wt X.wt P := by
  obtain ⟨B,hB,-,hw,-⟩ := h.dorm_split
  obtain ⟨c,hc,hc',P,hP,hb,hp⟩ := split_int (glow u) (glow_injective _) M B
    K.log.subRing h.bound hB
  exact ⟨c,hc,hc',P,hP,hb,fun i j hj => hp i j (hw hj)⟩

lemma Inj.integral_split (h : X.Inj K S Y M) :
    ∃ c : UltraGerm u ℤ, K.log.Sub c ∧ c ≠ 0 ∧
      ∃ P : Matrix I J (UltraGerm u ℤ), P * M = c • (1 : Matrix I I (UltraGerm u ℤ)) ∧
        K.log.All .sub P ∧ PreservesWeights Y.wt X.wt P := by
  obtain ⟨B,hB,-,hw,-⟩ := h.dorm_split
  obtain ⟨c,hc,hc',P,hP,hb,hp⟩ := split_int (glow u) (glow_injective _) M.transpose B.transpose
    K.log.subRing (fun i j => h.bound j i)
    (by
      change (M.map (glow u)).transpose * B.transpose = 1
      rw [← Matrix.transpose_mul, hB, Matrix.transpose_one])
  refine ⟨c,hc,hc',P.transpose,?_,fun i j => hb j i,fun i j hj => hp j i (hw hj)⟩
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_smul,
    Matrix.transpose_one] using congrArg Matrix.transpose hP

end Profile

end OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Flags.Arcs
section

/-!
# Induced flags along holomorphic arcs

The valuation ring of holomorphic germs embeds into formal power series via Taylor
expansion. Differentiating the compatible maps shows that transversality passes to
the induced frames. The analytic splittings have bounded pole order.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Flags

open Matrix PowerSeries Filter Specialization
open scoped Matrix.Norms.Operator Topology

variable {n m l : Type*}

section

-- Matrix Taylor series for index types in arbitrary universes.
def taylorMatrix (f : ℂ → Matrix m n ℂ) : Matrix m n ℂ⟦X⟧ :=
  .of fun i j => taylorSeries 0 (fun z => f z i j)

lemma taylorMatrix_apply (f : ℂ → Matrix m n ℂ) (i j) :
    taylorMatrix f i j = taylorSeries 0 (fun z => f z i j) := rfl

lemma taylorMatrix_const (M : Matrix m n ℂ) :
    taylorMatrix (fun _ => M) = M.map C :=
  Matrix.ext fun _ _ => taylorSeries_const ..

lemma taylorMatrix_congr {f g : ℂ → Matrix m n ℂ} (h : f =ᶠ[𝓝 0] g) : taylorMatrix f = taylorMatrix g :=
  Matrix.ext fun i j => taylorSeries_congr
    (h.mono fun _ he => congrArg (· i j) he)

lemma taylorMatrix_one [DecidableEq n] :
    taylorMatrix (fun _ => (1 : Matrix n n ℂ)) = 1 := by
  rw [taylorMatrix_const]; simp

end

variable [Fintype n] [Fintype m] [Fintype l]

section

variable {f : ℂ → Matrix m n ℂ}

private lemma taylorSeries_matrix_sum {x : ℂ} {ι : Type*} {s : Finset ι}
    {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    taylorSeries x (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, taylorSeries x (f i) := by
  rw [← taylorSeries_sum h]
  congr 1
  funext z
  rw [Finset.sum_apply]

lemma taylorMatrix_mul {g : ℂ → Matrix n l ℂ}
    (h : AnalyticAt ℂ f 0) (k : AnalyticAt ℂ g 0) :
    taylorMatrix (fun z => f z * g z) = taylorMatrix f * taylorMatrix g := by
  refine Matrix.ext fun i j => ?_
  simp only [taylorMatrix_apply, Matrix.mul_apply]
  rw [taylorSeries_matrix_sum (f := fun a z => f z i a * g z a j)
    (fun a _ => (h.op_apply i a).mul (k.op_apply a j))]
  exact Finset.sum_congr rfl fun a _ => taylorSeries_mul (h.op_apply i a) (k.op_apply a j)

lemma taylorMatrix_smul {s : ℂ → ℂ}
    (hs : AnalyticAt ℂ s 0) (h : AnalyticAt ℂ f 0) :
    taylorMatrix (fun z => s z • f z) = taylorSeries 0 s • taylorMatrix f :=
  Matrix.ext fun i j => taylorSeries_mul hs (h.op_apply i j)

lemma deriv_entry {z : ℂ} (h : DifferentiableAt ℂ f z) (i j) :
    deriv f z i j = deriv (fun z => f z i j) z := by
  let L := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  exact (L.hasFDerivAt.comp_hasDerivAt z h.hasDerivAt).deriv.symm

lemma taylorMatrix_deriv (h : AnalyticAt ℂ f 0) :
    taylorMatrix (deriv f) = (taylorMatrix f).map (PowerSeries.derivative (R := ℂ)) := by
  refine Matrix.ext fun i j => ?_
  rw [taylorMatrix_apply, Matrix.map_apply, taylorMatrix_apply, ← taylorSeries_deriv]
  apply taylorSeries_congr
  filter_upwards [h.eventually_analyticAt] with z hz
  exact deriv_entry hz.differentiableAt i j

lemma eq_of_taylorMatrix {g : ℂ → Matrix m n ℂ}
    (h : AnalyticAt ℂ f 0) (k : AnalyticAt ℂ g 0) (e : taylorMatrix f = taylorMatrix g) :
    f =ᶠ[𝓝 0] g := by
  have : ∀ᶠ z in 𝓝 0, ∀ i j, f z i j = g z i j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (taylorSeries_eq_iff (h.op_apply i j) (k.op_apply i j)).mp
        (congrArg (· i j) e)
  exact this.mono fun _ he => Matrix.ext he

lemma shift_taylorMatrix {d : m → ℤ} {e : n → ℤ} {a : ℤ}
    (h : AnalyticAt ℂ f 0) :
    ShiftGE d e a (taylorMatrix f) ↔ ∀ᶠ z in 𝓝 0, ShiftGE d e a (f z) := by
  constructor
  · intro hg
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : d i - e j < a
    · have := (taylorSeries_eq_zero_iff (h.op_apply i j)).mp (hg hij)
      exact this.mono fun _ he _ => he
    exact Eventually.of_forall fun _ h' => (hij h').elim
  · intro hg i j hij
    exact (taylorSeries_eq_zero_iff (h.op_apply i j)).mpr (hg.mono fun _ he => he hij)

variable [DecidableEq n] {A : Arc n}

lemma arc_mat (h : A.Hol) : AnalyticAt ℂ A.mat 0 := h

lemma arc_coor (h : A.Hol) : AnalyticAt ℂ A.coor 0 := by
  change AnalyticAt ℂ (fun z => ((A.basis z)⁻¹).val) 0
  simp only [GeneralLinearGroup.coe_inv]
  exact (arc_mat h).op_inv (A.basis 0).isUnit

/-- Taylor frame. -/
def taylorFrame (h : A.Hol) : Frame n ℂ⟦X⟧ where
  degree := A.degree
  basis := ⟨taylorMatrix A.mat, taylorMatrix A.coor, by
    rw [← taylorMatrix_mul (arc_mat h) (arc_coor h)]
    simp_rw [Arc.mat, Arc.coor, Frame.mat_mul_coor, taylorMatrix_one], by
    rw [← taylorMatrix_mul (arc_coor h) (arc_mat h)]
    simp_rw [Arc.mat, Arc.coor, Frame.coor_mul_mat, taylorMatrix_one]⟩

lemma taylorFrame_mat (h : A.Hol) : (taylorFrame h).mat = taylorMatrix A.mat := rfl
lemma taylorFrame_coor (h : A.Hol) : (taylorFrame h).coor = taylorMatrix A.coor := rfl

lemma taylorFrame_center (h : A.Hol) :
    (taylorFrame h).map constantCoeff = A.atPt 0 :=
  Frame.ext rfl (Units.ext (Matrix.ext fun _ _ => constantCoeff_taylorSeries ..))

/-- Connection matrix for a formal frame expressed in fixed flat coordinates. -/
def connection (F : Frame n ℂ⟦X⟧) :=
  F.coor * F.mat.map (PowerSeries.derivative (R := ℂ))

def trans (F : Frame n ℂ⟦X⟧) : Prop :=
  ShiftGE (fun i => -(F.degree i : ℤ)) (fun i => -(F.degree i : ℤ)) (-1) (connection F)

lemma trans_iff (h : A.Hol) : trans (taylorFrame h) ↔ A.Transverse := by
  rw [trans, connection, taylorFrame_coor, taylorFrame_mat, ← taylorMatrix_deriv (arc_mat h)]
  erw [← taylorMatrix_mul (arc_coor h) (arc_mat h).deriv,
    shift_taylorMatrix ((arc_coor h).op_mul (arc_mat h).deriv),
    Arc.Transverse, and_iff_right h]
  rfl

end

omit [Fintype m] [Fintype l] in
lemma deriv_mul_mat (P : Matrix m n ℂ⟦X⟧) (Q : Matrix n l ℂ⟦X⟧) :
    (P * Q).map (PowerSeries.derivative (R := ℂ)) = P * Q.map (PowerSeries.derivative (R := ℂ)) + P.map (PowerSeries.derivative (R := ℂ)) * Q := by
  refine Matrix.ext fun i j => ?_
  simp [Matrix.mul_apply, Derivation.leibniz, Finset.sum_add_distrib, mul_comm]

omit [Fintype n] [Fintype m] in
lemma deriv_map_C (M : Matrix m n ℂ) : (M.map C).map (PowerSeries.derivative (R := ℂ)) = 0 :=
  Matrix.ext fun _ _ => PowerSeries.derivative_C

section

variable [DecidableEq n] [DecidableEq m]
variable (F : Frame n ℂ⟦X⟧) (G : Frame m ℂ⟦X⟧)

/-- In split coordinates, a constant arrow intertwines connections. -/
lemma intertwine (M : Matrix m n ℂ) :
    (F.Twist G (M.map C)).map (PowerSeries.derivative (R := ℂ)) +
      connection G * F.Twist G (M.map C) =
      F.Twist G (M.map C) * connection F := by
  let T := F.Twist G (M.map C)
  have fac : G.mat * T = M.map C * F.mat := by
    dsimp only [T, Frame.Twist]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, G.mat_mul_coor, Matrix.one_mul]
  have der := congrArg (fun P => G.coor * ((P : Matrix m n ℂ⟦X⟧).map (PowerSeries.derivative (R := ℂ)))) fac
  rw [deriv_mul_mat, deriv_mul_mat, deriv_map_C, Matrix.zero_mul, add_zero,
    Matrix.mul_add, ← Matrix.mul_assoc, G.coor_mul_mat, Matrix.one_mul,
    ← Matrix.mul_assoc G.coor] at der
  rw [connection, der, Frame.Twist, connection, Matrix.mul_assoc _ F.mat,
    ← Matrix.mul_assoc F.mat, F.mat_mul_coor, Matrix.one_mul, Matrix.mul_assoc]

variable {F G} {M : Matrix m n ℂ}

lemma trans_cancel {c : ℂ⟦X⟧} (hc : c ≠ 0)
    (h : ShiftGE (fun i => -(F.degree i : ℤ)) (fun i => -(F.degree i : ℤ))
      (-1) (c • connection F)) : trans F := by
  intro i j hij
  have := h hij
  rw [Matrix.smul_apply, smul_eq_mul] at this
  exact (mul_eq_zero.mp this).resolve_left hc

lemma trans_mono (h : Strict true F G (M.map C)) (g : trans G) : trans F := by
  obtain ⟨h, c, hc, P, hP, split⟩ := h
  rw [ite_eq_left rfl] at split
  apply trans_cancel hc
  have der := (h.map' (PowerSeries.derivative (R := ℂ)) (map_zero (PowerSeries.derivative (R := ℂ)))).down (show (-1 : ℤ) ≤ 0 by decide)
  have := hP.zero_mul (der.add (ShiftGE.mul_zero g h))
  rw [intertwine, ← Matrix.mul_assoc, ← Frame.twist_mul, split,
    twist_smul, Frame.twist_one, Matrix.smul_mul, Matrix.one_mul] at this
  exact this

lemma trans_epi (h : Strict false F G (M.map C)) (f : trans F) : trans G := by
  obtain ⟨h, c, hc, P, hP, split⟩ := h
  rw [ite_eq_right (by decide)] at split
  apply trans_cancel hc
  have der := (h.map' (PowerSeries.derivative (R := ℂ)) (map_zero (PowerSeries.derivative (R := ℂ)))).down (show (-1 : ℤ) ≤ 0 by decide)
  have := ((h.zero_mul f).sub der).mul_zero hP
  rw [← intertwine, add_sub_cancel_left, Matrix.mul_assoc,
    ← Frame.twist_mul, split, twist_smul, Frame.twist_one, Matrix.mul_smul,
    Matrix.mul_one] at this
  exact this

end

namespace Germ

abbrev germs := (taylorSeriesHom 0).range
abbrev val := germs.val.toRingHom
abbrev scalar := algebraMap ℂ (↥germs)

lemma injective_val : Function.Injective val := Subtype.val_injective

omit [Fintype n] [Fintype m] in
lemma scalar_mat (M : Matrix m n ℂ) : (M.map scalar).map val = M.map C :=
  Matrix.ext fun i j => (germs.val.commutes _).trans (by rw [PowerSeries.algebraMap_eq]; rfl)

lemma mem {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) :
    taylorSeries 0 f ∈ germs := ⟨⟨f, h⟩, rfl⟩

lemma rep (x : germs) : ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ taylorSeries 0 f = val x := by
  obtain ⟨⟨f, h⟩, e⟩ := x.property
  exact ⟨f, h, e⟩

lemma divides (x y : germs) (hx : x ≠ 0)
    (le : (val x).order ≤ (val y).order) : x ∣ y := by
  obtain ⟨f, hf, fx⟩ := rep x
  obtain ⟨g, hg, gy⟩ := rep y
  have nz : taylorSeries 0 f ≠ 0 := by rw [fx, ← map_zero val]; exact injective_val.ne hx
  obtain ⟨r, u, hu, un, eu⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr
    (mt (taylorSeries_eq_zero_iff hf).mpr nz)
  rw [← fx, ← gy, order_taylorSeries hf, order_taylorSeries hg,
    hf.analyticOrderAt_eq_natCast.mpr ⟨u, hu, un, eu⟩] at le
  obtain ⟨v, hv, ev⟩ := (natCast_le_analyticOrderAt hg).mp le
  refine ⟨⟨_, mem (hv.div hu un)⟩, injective_val ?_⟩
  rw [map_mul, ← fx, ← gy]
  change _ = _ * taylorSeries 0 (v / u)
  rw [← taylorSeries_mul hf (hv.div hu un)]
  apply taylorSeries_congr
  filter_upwards [eu, ev, hu.continuousAt.eventually_ne un] with z eu ev ne
  rw [ev, Pi.mul_apply, eu, smul_eq_mul, smul_eq_mul, Pi.div_apply,
    mul_assoc, mul_div_cancel₀ _ ne]

lemma total (x y : germs) : x ∣ y ∨ y ∣ x := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  exact (le_total ..).imp (divides _ _ hx) (divides _ _ hy)

lemma germ_mat {f : ℂ → Matrix m n ℂ} (h : AnalyticAt ℂ f 0) :
    ∃ P : Matrix m n germs, P.map val = taylorMatrix f :=
  ⟨.of fun i j => ⟨_, mem (h.op_apply i j)⟩, rfl⟩

lemma rep_mat (P : Matrix m n germs) :
    ∃ f : ℂ → Matrix m n ℂ, AnalyticAt ℂ f 0 ∧ taylorMatrix f = P.map val := by
  choose f hf e using fun i j => rep (P i j)
  exact ⟨fun z => .of fun i j => f i j z, analyticAt_op_iff.mpr hf, Matrix.ext e⟩

variable [DecidableEq n]

lemma germ_frame {A : Arc n} (h : A.Hol) :
    ∃ F : Frame n germs, taylorFrame h = F.map val := by
  obtain ⟨P, hp⟩ := germ_mat (arc_mat h)
  obtain ⟨Q, hq⟩ := germ_mat (arc_coor h)
  rw [← taylorFrame_mat h] at hp
  rw [← taylorFrame_coor h] at hq
  have eq : P * Q = 1 := by
    suffices e : (P * Q).map val = (1 : Matrix n n germs).map val from
      Matrix.map_injective injective_val e
    rw [Matrix.map_mul, hp, hq, Frame.mat_mul_coor,
      Matrix.map_one val (map_zero _) (map_one _)]
  exact ⟨⟨A.degree, ⟨P, Q, eq, mul_eq_one_comm.mp eq⟩⟩,
    Frame.ext rfl (Units.ext hp.symm)⟩

lemma rep_frame (F : Frame n germs) :
    ∃ (A : Arc n) (h : A.Hol), taylorFrame h = F.map val := by
  classical
  obtain ⟨f, hf, ef⟩ := rep_mat F.mat
  obtain ⟨g, hg, eg⟩ := rep_mat F.coor
  have ev : ∀ᶠ z in 𝓝 0, f z * g z = 1 := by
    apply eq_of_taylorMatrix (hf.op_mul hg) (g := fun _ => 1) analyticAt_const
    rw [taylorMatrix_mul hf hg, ef, eg, ← Matrix.map_mul, F.mat_mul_coor, taylorMatrix_one,
      Matrix.map_one val (map_zero _) (map_one _)]
  let A : Arc n := ⟨F.degree, fun z => if h : f z * g z = 1 then
    ⟨f z, g z, h, mul_eq_one_comm.mp h⟩ else 1⟩
  have he : A.mat =ᶠ[𝓝 0] f := by
    filter_upwards [ev] with z hz
    change (A.basis z).val = f z
    dsimp only [A]
    rw [dite_eq_left hz]
  have h : A.Hol := hf.congr he.symm
  exact ⟨A, h, Frame.ext rfl (Units.ext ((taylorMatrix_congr he).trans ef))⟩

end Germ

lemma pole_bound {s : ℂ → ℂ} {f : ℂ → Matrix m n ℂ}
    (hs : AnalyticAt ℂ s 0) (nz : taylorSeries 0 s ≠ 0)
    (hf : AnalyticAt ℂ f 0) :
    ∃ N : ℕ, ∀ᶠ z in 𝓝[≠] 0, s z ≠ 0 ∧
      ‖(s z)⁻¹ • f z‖ ≤ (‖z‖ ^ N)⁻¹ := by
  obtain ⟨r, u, hu, un, eu⟩ := hs.exists_eventuallyEq_pow_smul_nonzero_iff.mpr
    (mt (taylorSeries_eq_zero_iff hs).mpr nz)
  have cont : ContinuousAt (fun z => ‖z • (u z)⁻¹ • f z‖) (0 : ℂ) :=
    (continuousAt_id.smul ((hu.continuousAt.inv₀ un).smul hf.continuousAt)).norm
  have ev : ∀ᶠ z : ℂ in 𝓝 0, ‖z • (u z)⁻¹ • f z‖ < 1 :=
    cont.eventually (gt_mem_nhds (by simp))
  refine ⟨r + 1, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eu.filter_mono nhdsWithin_le_nhds,
    (hu.continuousAt.eventually_ne un).filter_mono nhdsWithin_le_nhds,
    ev.filter_mono nhdsWithin_le_nhds] with z hz eu uz ev
  change z ≠ 0 at hz
  rw [eu, sub_zero, smul_eq_mul]
  refine ⟨mul_ne_zero (pow_ne_zero _ hz) uz, ?_⟩
  rw [← one_div (‖z‖ ^ _), le_div_iff₀' (pow_pos (norm_pos_iff.mpr hz) _),
    ← norm_pow, ← norm_smul, smul_smul, pow_succ', mul_inv, mul_assoc,
    mul_inv_cancel_left₀ (pow_ne_zero _ hz), ← smul_smul]
  exact ev.le

variable [DecidableEq n] [DecidableEq m]
variable {A : Arc n} {B : Arc m} {M : Matrix m n ℂ}

lemma realize_arrow (a : A.Hol) (b : B.Hol)
    {f : ℂ → Matrix m n ℂ} (hf : AnalyticAt ℂ f 0)
    (h : (taylorFrame a).Arrow (taylorFrame b) (taylorMatrix f)) :
    ∀ᶠ z in 𝓝 0, (A.atPt z).Arrow (B.atPt z) (f z) := by
  rw [Frame.Arrow, Frame.Twist, taylorFrame_mat, taylorFrame_coor,
    ← taylorMatrix_mul (arc_coor b) hf,
    ← taylorMatrix_mul ((arc_coor b).op_mul hf) (arc_mat a),
    PreservesFlag, shift_taylorMatrix (((arc_coor b).op_mul hf).op_mul (arc_mat a))] at h
  exact h

namespace Germ

omit [DecidableEq m] in
lemma realize_split {P : Matrix n m germs} {Q : Matrix m n germs} {c : germs}
    {f : ℂ → Matrix n m ℂ} {g : ℂ → Matrix m n ℂ} {s : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (hs : AnalyticAt ℂ s 0)
    (ef : taylorMatrix f = P.map val) (eg : taylorMatrix g = Q.map val)
    (es : taylorSeries 0 s = val c)
    (h : P * Q = c • (1 : Matrix n n germs)) :
    ∀ᶠ z in 𝓝 0, f z * g z = s z • (1 : Matrix n n ℂ) := by
  apply eq_of_taylorMatrix (hf.op_mul hg) (g := fun z => s z • 1) (hs.smul analyticAt_const)
  rw [taylorMatrix_mul hf hg, ef, eg, ← Matrix.map_mul, h,
    Matrix.map_smulₛₗ val val c (map_mul val c),
    Matrix.map_one val (map_zero _) (map_one _),
    taylorMatrix_smul hs analyticAt_const, es, taylorMatrix_one]

lemma realize {F : Frame n germs} {G : Frame m germs} {mono : Bool}
    (a : A.Hol) (b : B.Hol)
    (ea : taylorFrame a = F.map val) (eb : taylorFrame b = G.map val)
    (h : Strict mono F G (M.map scalar)) :
    Strict mono (taylorFrame a) (taylorFrame b) (M.map C) ∧
    if mono then A.Inj B M else A.Surj B M := by
  have formal := h.map val injective_val
  rw [← ea, ← eb, scalar_mat] at formal
  refine ⟨formal, ?_⟩
  obtain ⟨_, c, hc, P, hP, split⟩ := h
  obtain ⟨f, hf, ef⟩ := rep_mat P
  obtain ⟨s, hs, es⟩ := rep c
  obtain ⟨N, bound⟩ := pole_bound hs
    (by rw [es, ← map_zero val]; exact injective_val.ne hc) hf
  have fw := realize_arrow a b (f := fun _ => M) analyticAt_const
    (by rw [taylorMatrix_const]; exact formal.1)
  have bw := realize_arrow b a hf (by rw [ea, eb, ef]; exact arrow_map hP val)
  have ev := ((fw.and bw).filter_mono nhdsWithin_le_nhds).and bound
  have eM : taylorMatrix (fun _ => M) = (M.map scalar).map val := by
    rw [scalar_mat, taylorMatrix_const]
  split_ifs at split ⊢
  · have e := realize_split hf analyticAt_const hs ef eM es split
    refine ⟨N, ?_⟩
    filter_upwards [ev, e.filter_mono nhdsWithin_le_nhds]
      with z ⟨⟨hf, hb⟩, hn, bd⟩ he
    refine ⟨hf, _, arrow_smul hb _, ?_, bd⟩
    rw [Matrix.smul_mul, he, smul_smul, inv_mul_cancel₀ hn, one_smul]
  · have e := realize_split analyticAt_const hf hs eM ef es split
    refine ⟨N, ?_⟩
    filter_upwards [ev, e.filter_mono nhdsWithin_le_nhds]
      with z ⟨⟨hf, hb⟩, hn, bd⟩ he
    refine ⟨hf, _, arrow_smul hb _, ?_, bd⟩
    rw [Matrix.mul_smul, he, smul_smul, inv_mul_cancel₀ hn, one_smul]

end Germ

open Germ

/-- Restriction of an arc flag. -/
theorem restrict_arc (b : B.Transverse)
    (mono : ∃ Q : Matrix n m ℂ, Q * M = 1) :
    ∃ (A : Arc n) (a : A.Transverse), A.Inj B M ∧
      Strict true (taylorFrame a.1) (taylorFrame b.1) (M.map C) := by
  obtain ⟨G, eb⟩ := germ_frame b.1
  obtain ⟨Q, hQ⟩ := mono
  have hm : Q.map scalar * M.map scalar = 1 := by
    rw [← Matrix.map_mul, hQ, Matrix.map_one scalar (map_zero _) (map_one _)]
  obtain ⟨F, h⟩ := exists_strict_mono total ⟨_, hm⟩ G
  obtain ⟨A, a, ea⟩ := rep_frame F
  obtain ⟨formal, analytic⟩ := realize a b.1 ea eb h
  exact ⟨A, (trans_iff a).mp (trans_mono formal ((trans_iff b.1).mpr b)), analytic, formal⟩

/-- Quotient of an arc flag. -/
theorem quotient_arc (a : A.Transverse)
    (epi : ∃ Q : Matrix n m ℂ, M * Q = 1) :
    ∃ (B : Arc m) (b : B.Transverse), A.Surj B M ∧
      Strict false (taylorFrame a.1) (taylorFrame b.1) (M.map C) := by
  obtain ⟨F, ea⟩ := germ_frame a.1
  obtain ⟨Q, hQ⟩ := epi
  have he : M.map scalar * Q.map scalar = 1 := by
    rw [← Matrix.map_mul, hQ, Matrix.map_one scalar (map_zero _) (map_one _)]
  obtain ⟨G, h⟩ := exists_strict_epi total ⟨_, he⟩ F
  obtain ⟨B, b, eb⟩ := rep_frame G
  obtain ⟨formal, analytic⟩ := realize a.1 b ea eb h
  exact ⟨B, (trans_iff b).mp (trans_epi formal ((trans_iff a.1).mpr a)), analytic, formal⟩

end OAI.NumberTheory.Transcendence.Schanuel.Flags

end
end
