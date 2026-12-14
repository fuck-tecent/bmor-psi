import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Convex.ConvexSpace.Module
import Mathlib.GroupTheory.Coset.Card
import Mathlib.NumberTheory.Modular
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part001Poisson
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part019Siegel
import Conjectures.Goldbach.OaiDec12B19Schanuel.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist.Lattice
section

/-! # Elliptic lattice coordinates and twisting assertions

For elliptic part of activation (Schanuel).
Axes in order τ,1. Label x is real coordinate **pair** for the
variable z=arg τ x on ℂ; frequency p also a real pair. Throughout
move them both by inverse transpose when acting on τ by SL₂.
Examples of interest may have z mod lattice small; lattice guard
is automatic for bounded levels in tall charts (Off.guard).

Target Gate: matrix f(z) for each τ,p meromorphic on the elliptic
curve, twisting by a character in each row (paper F9; det=1;
here do not require any coherence as p varies). Singularities
**only at lattice**, pole order ≤2. Modular covariance exact with
p in the universal cover not taken modulo ℤ². `Peel` certificate
of how tame the pole is near z=0: z² f(z) equals finite word
in constant unitary matrices and diag(z,1), times analytic
SL₂ matrix (write as a left factor independent of z times a
perturbation of identity vanishing at z=0).

Phase trick e.g. p a dual grid vector shifted by fixed thirds
(real label coordinates mod levels transported with it).
Quantitative bounds require frequency avoiding half-points.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist

open UpperHalfPlane Filter
open scoped Topology

open scoped Matrix MatrixGroups

abbrev Row := Fin 2 → ℝ
abbrev IntRow := Fin 2 → ℤ
abbrev Block := Matrix (Fin 2) (Fin 2) ℂ

def arg (τ : ℍ) (p : Row) : ℂ := p 0 * (τ : ℂ) + p 1

def inc (n : IntRow) : Row := fun i => n i

def lat (τ : ℍ) (n : IntRow) : ℂ := arg τ (inc n)

def Potential : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, 1 / 2 ≤ τ.im →
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ z : ℂ, ∀ δ : ℝ, 0 < δ → (∀ n, δ ≤ dist z (lat τ n)) →
        f z ≠ 0 ∧
          |Real.log ‖f z‖ - Real.pi * z.im ^ 2 / τ.im| ≤ C * τ.im + |Real.log δ|

def phase (n : IntRow) (p : Row) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((p 0 : ℂ) * n 1 - (p 1 : ℂ) * n 0))

def phased (n : IntRow) (p : Row) : Block :=
  !![phase n p, 0; 0, phase n (-p)]

def move (γ : SL(2, ℤ)) (p : Row) : Row :=
  (γ⁻¹).val.transpose.map (Int.cast (R := ℝ)) *ᵥ p

def Off (p : Row) : Prop := ∀ n, p ≠ inc n

def Away (τ : ℍ) (z : ℂ) : Prop := ∀ n, z ≠ lat τ n

def Guard (τ : ℍ) (h : ℝ) (z : ℂ) : Prop :=
  ∀ n, Real.exp (-h) ≤ dist z (lat τ n)

def Valid (p : Row) : Prop := Off (p + p)

def layer (z : ℂ) : Block := !![z,0; 0,1]

open scoped Matrix.Norms.Elementwise

structure Peel (f : ℂ → Block) (M : ℝ) where
  g : ℂ → Block
  u : Fin 4 → Block
  unitary : ∀ i, u i ∈ unitary Block
  special : ∀ i, (u i).det = 1
  hol : ∀ z : ℂ, ‖z‖ ≤ 1 / 4 → ∀ a b, DifferentiableAt ℂ (fun w => (g w) a b) z
  det : ∀ z : ℂ, ‖z‖ ≤ 1 / 4 → (g z).det = 1
  bound : ∀ z : ℂ, ‖z‖ ≤ 1 / 4 → ‖g z‖ ≤ M
  eqn : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 / 4 →
    z ^ 2 • f z =
      g z * layer z * u 0 * layer z * u 1 * layer z * u 2 * layer z * u 3

def coord (τ : ℍ) (p z : Row) (f : ℍ → Row → ℂ → Block) : Block :=
  f τ p (arg τ z)

structure Gate where
  G : ℍ → Row → ℂ → Block
  C : ℝ
  pos : 0 < C
  det (τ : ℍ) (p : Row) (z : ℂ) : Valid p → Away τ z → (G τ p z).det = 1
  lattice (τ : ℍ) (p : Row) (z : ℂ) (n : IntRow) :
    Valid p → Away τ z →
      G τ p (z + lat τ n) = phased n p * G τ p z
  transform (γ : SL(2, ℤ)) (τ : ℍ) (p x : Row) :
    Valid p → Off x → coord (γ • τ) (move γ p) (move γ x) G = coord τ p x G
  hol (τ : ℍ) (p : Row) (z : ℂ) : Valid p → Away τ z →
    ∀ a b, DifferentiableAt ℂ (fun w => (G τ p w) a b) z
  holBase (p x : Row) : Valid p → Off x → ∀ τ : ℍ, ∀ a b,
    DifferentiableAt ℂ (fun t => (coord (ofComplex t) p x G) a b) (τ : ℂ)
  bound (τ : ℍ) (Y : 1 / 2 ≤ τ.im) (p : Row) (h : ℝ) (z : ℂ) :
    0 ≤ h → Guard τ h (arg τ (p+p)) → Guard τ h z →
      ‖G τ p z‖ ≤ Real.exp (C * (τ.im + h))
  peel (τ : ℍ) (Y : 1 / 2 ≤ τ.im) (p : Row) (h : ℝ) :
    0 ≤ h → Guard τ h (arg τ (p+p)) → Peel (G τ p) (Real.exp (C * (τ.im + h)))

def HasTwist : Prop := Nonempty Gate

@[simp] lemma arg_zero (τ : ℍ) : arg τ 0 = 0 := by simp [arg]

lemma arg_add (τ : ℍ) (p q : Row) : arg τ (p + q) = arg τ p + arg τ q := by
  simp [arg]
  ring

lemma arg_neg (τ : ℍ) (p : Row) : arg τ (-p) = -arg τ p := by
  simp [arg]; ring

@[simp] lemma inc_zero : inc 0 = 0 := by ext; simp [inc]

lemma inc_add (m n : IntRow) : inc (m+n) = inc m + inc n := by ext; simp [inc]

lemma inc_neg (m : IntRow) : inc (-m) = -inc m := by ext; simp [inc]

@[simp] lemma lat_zero (τ : ℍ) : lat τ 0 = 0 := by simp [lat]

lemma lat_add (τ : ℍ) (m n : IntRow) : lat τ (m+n) = lat τ m + lat τ n := by
  simp [lat, inc_add, arg_add]

lemma lat_neg (τ : ℍ) (m : IntRow) : lat τ (-m) = -lat τ m := by
  simp [lat, inc_neg, arg_neg]

lemma arg_injective (τ : ℍ) : Function.Injective (arg τ) := by
  intro p q h
  have t := congrArg Complex.im h
  simp [arg, τ.im_ne_zero] at t
  simp [arg, t] at h
  ext i
  fin_cases i <;> assumption

lemma away_iff (τ : ℍ) (p : Row) : Away τ (arg τ p) ↔ Off p := by
  simp [Away, lat, (arg_injective τ).eq_iff, Off]

lemma Guard.away {τ : ℍ} {h} {z} (hg : Guard τ h z) : Away τ z := fun n =>
  dist_pos.mp ((Real.exp_pos _).trans_le (hg n))

lemma Valid.off {p} (hp : Valid p) : Off p := by
  intro n e
  exact hp (n+n) (by rw [e, inc_add])

def shift (γ : SL(2, ℤ)) (n : IntRow) : IntRow := (γ⁻¹).val.transpose *ᵥ n

lemma move_inc (γ : SL(2, ℤ)) (n : IntRow) : move γ (inc n) = inc (shift γ n) := by
  ext
  simp [move, inc, shift, Matrix.mulVec, dotProduct]

lemma move_one (p) : move 1 p = p := by simp [move]

lemma move_mul (γ δ) (p) : move (γ * δ) p = move γ (move δ p) := by
  simp only [move, mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul, Matrix.mulVec_mulVec]
  congr 1
  exact Matrix.map_mul (L := (γ⁻¹).val.transpose) (M := (δ⁻¹).val.transpose) (f := Int.castRingHom ℝ)

lemma move_add (γ) (p q) : move γ (p + q) = move γ p + move γ q := by
  simp [move, Matrix.mulVec_add]

lemma move_neg (γ) (p) : move γ (-p) = -move γ p := by simp [move, Matrix.mulVec_neg]

lemma Off.move' {p} (hp : Off p) (γ) : Off (move γ p) := by
  intro n e
  apply hp (shift γ⁻¹ n)
  rw [← move_inc, ← e, ← move_mul, inv_mul_cancel, move_one]

lemma Valid.move' {p} (hp : Valid p) (γ) : Valid (move γ p) := by
  unfold Valid
  rw [← move_add]
  exact Off.move' hp γ

lemma arg_nsmul (τ : ℍ) (p : Row) (n : ℕ) :
    arg τ (n • p) = (n : ℂ) * arg τ p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, arg_add, ih]
    push_cast
    ring

lemma inc_nsmul (x : IntRow) (n : ℕ) : inc (n • x) = n • inc x := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, succ_nsmul, inc_add, ih]

lemma lat_nsmul (τ : ℍ) (x : IntRow) (n : ℕ) :
    lat τ (n • x) = (n : ℂ) * lat τ x := by
  rw [lat, inc_nsmul, arg_nsmul]; rfl

lemma norm_lat {τ : ℍ} (Y : 1 / 2 ≤ τ.im) {x : IntRow} (hx : x ≠ 0) :
    1 / 2 ≤ ‖lat τ x‖ := by
  by_cases h : x 0 = 0
  · have : x 1 ≠ 0 := fun e => hx <| by ext i; fin_cases i <;> assumption
    simp [lat, arg, inc, h]
    have : (1 : ℝ) ≤ |(x 1 : ℝ)| := by exact_mod_cast Int.one_le_abs this
    linarith
  · apply le_trans _ (Complex.abs_im_le_norm _)
    simp [lat, arg, inc, abs_mul, abs_of_pos τ.im_pos]
    have : (1 : ℝ) ≤ |(x 0 : ℝ)| := by exact_mod_cast Int.one_le_abs h
    simpa using Y.trans (le_mul_of_one_le_left τ.im_pos.le this)

def Level (d : ℕ) (p : Row) : Prop := ∃ n, d • p = inc n

lemma Level.move' {d} {p} (hp : Level d p) (γ) : Level d (move γ p) := by
  rcases hp with ⟨n,rfl'⟩
  refine ⟨shift γ n, ?_⟩
  rw [← move_inc, ← rfl']
  simp only [move, Matrix.mulVec_smul]

lemma Off.guard {τ : ℍ} (Y : 1 / 2 ≤ τ.im) {p} (hp : Off p) {d : ℕ}
    (lev : Level d p) (hd : 0 < d) {h : ℝ} (dh : 2 * d ≤ Real.exp h) :
    Guard τ h (arg τ p) := by
  intro n
  rw [Real.exp_neg, ← one_div, dist_eq_norm]
  apply (div_le_iff₀ (Real.exp_pos _)).2
  rcases lev with ⟨m,e⟩
  have f : lat τ (m + -(d • n)) = d * (arg τ p - lat τ n) := by
    rw [lat_add, lat_neg, lat_nsmul, lat, ← e, arg_nsmul]; ring
  have a := (away_iff τ p).mpr hp n
  have c : lat τ (m + -(d • n)) ≠ 0 := by
    rw [f]; exact mul_ne_zero (by exact_mod_cast hd.ne') (sub_ne_zero.mpr a)
  have b := norm_lat (x := m + -(d • n)) Y (fun he => c (by rw [he, lat_zero]))
  rw [f, norm_mul, Complex.norm_natCast] at b
  nlinarith [norm_nonneg (arg τ p - lat τ n)]

end OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Alphabet
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

/-- Finite set of cardinality a power of two. (No structure, since all permutations
are allowed.) -/
class Alphabet (X : Type) : Prop where
  card : ∃ n : ℕ, Nat.card X = 2 ^ n

/-- Log-size, also squared speed of anchor. -/
def width (X : Type) : ℝ := Real.log (Nat.card X)

variable {X Y Z : Type}

lemma Alphabet.card_pos (X : Type) [Alphabet X] : 0 < Nat.card X := by
  obtain ⟨n, h⟩ := Alphabet.card (X := X)
  rw [h]
  positivity

scoped instance (priority := low) Alphabet.finite [Alphabet X] : Finite X :=
  (Nat.card_pos_iff.mp (Alphabet.card_pos X)).2

scoped instance (priority := low) Alphabet.nonempty [Alphabet X] : Nonempty X :=
  (Nat.card_pos_iff.mp (Alphabet.card_pos X)).1

namespace Alphabet

theorem of_dvd [Alphabet Y] (d : Nat.card X ∣ Nat.card Y) : Alphabet X := by
  obtain ⟨n, h⟩ := card (X := Y)
  rw [h] at d
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
  exact ⟨k, hk⟩

theorem of_equiv [Alphabet X] (e : X ≃ Y) : Alphabet Y :=
  of_dvd (Nat.card_congr e.symm).dvd

theorem of_subsingleton [Nonempty X] [Subsingleton X] : Alphabet X :=
  ⟨0, Nat.card_unique⟩

instance : Alphabet Unit := of_subsingleton

instance : Alphabet Bool := ⟨1, by simp⟩

instance (n : ℕ) : Alphabet (Fin (2^n)) := ⟨n, Nat.card_fin _⟩

instance : Alphabet (Fin 2) := inferInstanceAs (Alphabet (Fin (2^1)))

instance (n : ℕ) : Alphabet (ZMod (2^n)) := ⟨n, Nat.card_zmod _⟩

instance : Alphabet (ZMod 2) := inferInstanceAs (Alphabet (ZMod (2^1)))

instance [Alphabet X] [Alphabet Y] : Alphabet (X × Y) := by
  obtain ⟨n, h⟩ := card (X := X)
  obtain ⟨m, i⟩ := card (X := Y)
  exact ⟨n + m, by rw [pow_add, Nat.card_prod, h, i]⟩

instance {Y : X → Type} [Finite X] [∀ x, Alphabet (Y x)] :
    Alphabet ((x : X) → Y x) := by
  cases nonempty_fintype X
  choose n h using fun x => card (X := Y x)
  exact ⟨_, by rw [Nat.card_pi]; simp_rw [h]; exact Finset.prod_pow_eq_pow_sum _ _ _⟩

instance [Alphabet X] [AddGroup X] (s : AddSubgroup X) : Alphabet s :=
  of_dvd s.card_addSubgroup_dvd_card

instance [Alphabet X] [AddGroup X] (s : AddSubgroup X) : Alphabet (X ⧸ s) :=
  of_dvd s.card_quotient_dvd_card

end Alphabet

lemma width_nonneg (X : Type) : 0 ≤ width X := by
  by_cases h : Nat.card X = 0
  · simp [width, h]
  · exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero h)

lemma width_subsingleton (X : Type) [Nonempty X] [Subsingleton X] :
    width X = 0 := by simp [width, Nat.card_unique]

lemma width_congr (e : X ≃ Y) : width X = width Y := by
  simp [width, Nat.card_congr e]

@[simp] lemma width_prod (X Y : Type) [Alphabet X] [Alphabet Y] :
    width (X × Y) = width X + width Y := by
  simp only [width, Nat.card_prod, Nat.cast_mul]
  have := Alphabet.card_pos X
  have := Alphabet.card_pos Y
  exact Real.log_mul (by positivity) (by positivity)

/-- Permute second register controlled by first. -/
def byKey (f : X → Equiv.Perm Y) : Equiv.Perm (X × Y) :=
  (Equiv.refl X).prodShear f

@[simp] lemma byKey_apply (f : X → Equiv.Perm Y) (z : X × Y) :
    byKey f z = (z.1, f z.1 z.2) := rfl

@[simp] lemma byKey_symm_apply (f : X → Equiv.Perm Y) (z : X × Y) :
    (byKey f).symm z = (z.1, (f z.1).symm z.2) := rfl

section

variable [AddGroup Y]

def shear (f : X → Y) : Equiv.Perm (X × Y) :=
  byKey (fun x => Equiv.subRight (f x))

@[simp] lemma shear_apply (f : X → Y) (z : X × Y) :
    shear f z = (z.1, z.2 - f z.1) := rfl

@[simp] lemma shear_symm_apply (f : X → Y) (z : X × Y) :
    (shear f).symm z = (z.1, z.2 + f z.1) := rfl

lemma shear_neg (f : X → Y) : shear (fun x => -f x) = (shear f).symm := by ext <;> simp

end

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Interpolation.Law
section

/-!
# Finite laws

We use finite probability calculations (including choosing auxiliary random
configurations), for instance taking laws of products of independent elements
of a number ring and studying expectations against characters.

This module sets up convenient API for such calculations using
`Convexity.StdSimplex`. We make a type synonym for our namespace / dot symbol.
-/

section

noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Interpolation

open Finset Convexity

/-- A finitely supported probability law. -/
def Law (A : Type*) := StdSimplex ℝ A

namespace Law

variable {A B C M N ι : Type*}

section Basic

def toSimplex (μ : Law A) : StdSimplex ℝ A := μ
def weight (μ : Law A) : A →₀ ℝ := μ.toSimplex.weights
def supp (μ : Law A) : Finset A := μ.weight.support

theorem ext {μ ν : Law A} (h : ∀ a, μ.weight a = ν.weight a) :
    μ = ν :=
  StdSimplex.ext (Finsupp.ext h)

theorem nonneg (μ : Law A) (a : A) : 0 ≤ μ.weight a := μ.toSimplex.nonneg a

theorem total (μ : Law A) : ∑ a ∈ μ.supp, μ.weight a = 1 := μ.toSimplex.total

theorem mem_supp {μ : Law A} {a : A} : a ∈ μ.supp ↔ μ.weight a ≠ 0 :=
  Finsupp.mem_support_iff

theorem mem_supp_pos {μ : Law A} {a : A} : a ∈ μ.supp ↔ 0 < μ.weight a :=
  mem_supp.trans (μ.nonneg a).lt_iff_ne'.symm

theorem nonempty (μ : Law A) : μ.supp.Nonempty := μ.toSimplex.support_weights_nonempty

/-! ### Expectation -/

variable [AddCommMonoid M] [Module ℝ M]

def avg (μ : Law A) (f : A → M) : M :=
  ∑ a ∈ μ.supp, μ.weight a • f a

local instance fieldsch1916p0 : OAI.schProjectionType (@ConvexSpace.ofModule) := @ConvexSpace.ofModule in
local instance fieldsch1916p1 : OAI.schProjectionType (@IsModuleConvexSpace.of_module) := @IsModuleConvexSpace.of_module in
theorem avg_eq (μ : Law A) (f : A → M) :
    μ.avg f = μ.toSimplex.iConvexComb f :=
  (iConvexComb_eq_sum ..).symm

theorem avg_congr {μ : Law A} {f g : A → M}
    (h : ∀ a ∈ μ.supp, f a = g a) : μ.avg f = μ.avg g :=
  sum_congr rfl fun a ha => by rw [h a ha]

@[simp] theorem avg_const (μ : Law A) (x : M) :
    μ.avg (fun _ => x) = x := by
  rw [avg, ← sum_smul, total, one_smul]

theorem avg_add (μ : Law A) (f g : A → M) :
    μ.avg (fun a => f a + g a) = μ.avg f + μ.avg g := by
  simp only [avg, smul_add, sum_add_distrib]

theorem avg_sub {P : Type*} [AddCommGroup P] [Module ℝ P] (μ : Law A) (f g : A → P) :
    μ.avg (fun a => f a - g a) = μ.avg f - μ.avg g := by
  simp only [avg, smul_sub, sum_sub_distrib]

theorem avg_sum (μ : Law A) (s : Finset ι) (f : A → ι → M) :
    μ.avg (fun a => ∑ i ∈ s, f a i) = ∑ i ∈ s, μ.avg (fun a => f a i) := by
  simp only [avg, smul_sum]
  rw [sum_comm]

theorem map_avg_linear [AddCommMonoid N] [Module ℝ N]
    (μ : Law A) (L : M →ₗ[ℝ] N) (f : A → M) :
    L (μ.avg f) = μ.avg (fun a => L (f a)) := by
  simp only [avg, map_sum, map_smul]

theorem ofReal_avg (μ : Law A) (f : A → ℝ) :
    ((μ.avg f : ℝ) : ℂ) = μ.avg (fun a => (f a : ℂ)) :=
  map_avg_linear μ Complex.ofRealAm.toLinearMap f

theorem avg_smul {R : Type*} [DistribSMul R M] [SMulCommClass ℝ R M]
    (μ : Law A) (r : R) (f : A → M) :
    μ.avg (fun a => r • f a) = r • μ.avg f := by
  simp only [avg, smul_sum, smul_comm _ r]

theorem avg_smul_const (μ : Law A) (f : A → ℝ) (x : M) :
    μ.avg (fun a => f a • x) = μ.avg f • x := by
  simp only [avg, sum_smul, smul_smul, smul_eq_mul]

section
variable {R : Type*} [CommSemiring R] [Module ℝ R] [SMulCommClass ℝ R R]
theorem avg_const_mul (μ : Law A) (r : R) (f : A → R) :
    μ.avg (fun a => r * f a) = r * μ.avg f :=
  μ.avg_smul r f
theorem avg_mul_const (μ : Law A) (f : A → R) (r : R) :
    μ.avg (fun a => f a * r) = μ.avg f * r := by
  simp only [mul_comm _ r, avg_const_mul]
end

local instance fieldsch1916p2 : OAI.schProjectionType (@ConvexSpace.ofModule) := @ConvexSpace.ofModule in
theorem avg_comm (μ : Law A) (ν : Law B) (f : A → B → M) :
    μ.avg (fun a => ν.avg (f a)) = ν.avg (fun b => μ.avg (fun a => f a b)) := by
  simp only [avg_eq]
  exact iConvexComb_comm ..

theorem avg_eq_sum (μ : Law A) (f : A → M) {s : Finset A} (h : μ.supp ⊆ s) :
    μ.avg f = ∑ a ∈ s, μ.weight a • f a :=
  sum_subset h fun a _ ha => by rw [not_not.mp (mt mem_supp.mpr ha), zero_smul]

theorem avg_ite_eq [DecidableEq A] (μ : Law A) (x : A) (f : A → M) :
    μ.avg (fun a => if a = x then f a else 0) = μ.weight x • f x := by
  simp only [avg, smul_ite, smul_zero, sum_ite_eq', mem_supp]
  split
  · rfl
  · rename_i h; rw [not_not.mp h, zero_smul]

theorem weight_eq [DecidableEq A] (μ : Law A) (x : A) :
    μ.weight x = μ.avg (fun a => if a = x then (1 : ℝ) else 0) := by
  rw [avg_ite_eq, smul_eq_mul, mul_one]

theorem ext_avg {μ ν : Law A}
    (h : ∀ f : A → ℝ, μ.avg f = ν.avg f) : μ = ν := by
  classical
  apply Law.ext; rintro x
  rw [weight_eq μ, weight_eq ν, h]

end Basic

/-! ### Bounds -/

theorem avg_mono (μ : Law A) {f g : A → ℝ}
    (h : ∀ a ∈ μ.supp, f a ≤ g a) : μ.avg f ≤ μ.avg g :=
  sum_le_sum fun _ ha => mul_le_mul_of_nonneg_left (h _ ha) (μ.nonneg _)

theorem avg_nonneg (μ : Law A) {f : A → ℝ}
    (h : ∀ a ∈ μ.supp, 0 ≤ f a) : 0 ≤ μ.avg f :=
  (μ.avg_const 0).symm.trans_le (μ.avg_mono h)

theorem avg_le (μ : Law A) {f : A → ℝ} {r : ℝ}
    (h : ∀ a ∈ μ.supp, f a ≤ r) : μ.avg f ≤ r :=
  (μ.avg_mono h).trans_eq (μ.avg_const r)

theorem avg_pos_iff (μ : Law A) {f : A → ℝ}
    (h : ∀ a ∈ μ.supp, 0 ≤ f a) :
    0 < μ.avg f ↔ ∃ a ∈ μ.supp, 0 < f a := by
  refine ⟨fun h' => ?_, ?_⟩
  · by_contra! hn
    exact h'.not_ge (μ.avg_le hn)
  · rintro ⟨a,ha,hfa⟩
    exact sum_pos' (fun _ hx => mul_nonneg (μ.nonneg _) (h _ hx))
      ⟨a,ha,mul_pos (mem_supp_pos.mp ha) hfa⟩

theorem single_le_avg (μ : Law A) {f : A → ℝ}
    (h : ∀ a ∈ μ.supp, 0 ≤ f a) (a : A) :
    μ.weight a * f a ≤ μ.avg f := by
  classical
  rw [← smul_eq_mul, ← avg_ite_eq]
  exact μ.avg_mono fun x hx => by split; exact le_rfl; exact h _ hx

theorem sq_avg_le (μ : Law A) (f : A → ℝ) :
    μ.avg f ^ 2 ≤ μ.avg (fun a => f a ^ 2) := by
  have h : 0 ≤ μ.avg (fun a => (f a - μ.avg f)^2) :=
    μ.avg_nonneg fun _ _ => sq_nonneg _
  simp only [sub_sq, avg_add, avg_sub, avg_mul_const, avg_const_mul, avg_const] at h
  linarith

section
variable [SeminormedAddCommGroup M] [NormedSpace ℝ M]

theorem norm_avg (μ : Law A) (f : A → M) :
    ‖μ.avg f‖ ≤ μ.avg (fun a => ‖f a‖) := by
  refine norm_sum_le_of_le _ fun a _ => ?_
  rw [norm_smul, Real.norm_of_nonneg (μ.nonneg _), smul_eq_mul]

theorem norm_avg_le (μ : Law A) {f : A → M} {r : ℝ}
    (h : ∀ a ∈ μ.supp, ‖f a‖ ≤ r) : ‖μ.avg f‖ ≤ r :=
  (μ.norm_avg f).trans (μ.avg_le h)

theorem sq_norm_avg_le (μ : Law A) (f : A → M) :
    ‖μ.avg f‖ ^ 2 ≤ μ.avg (fun a => ‖f a‖ ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (μ.norm_avg f) _).trans (μ.sq_avg_le _)
end

variable [AddCommMonoid M] [Module ℝ M]

/-! ### Basic constructions -/

def single (a : A) : Law A := StdSimplex.single a

def map (μ : Law A) (f : A → B) : Law B := μ.toSimplex.map f

def bind (μ : Law A) (ν : A → Law B) : Law B :=
  (μ.toSimplex.iConvexComb (fun a => (ν a).toSimplex) : StdSimplex ℝ B)

section
local instance fieldsch1916p3 : OAI.schProjectionType (@ConvexSpace.ofModule) := @ConvexSpace.ofModule

@[simp] theorem avg_single (a : A) (f : A → M) :
    (single a).avg f = f a := by
  rw [avg_eq]
  exact iConvexComb_single _ _

@[simp] theorem avg_map (μ : Law A) (f : A → B) (g : B → M) :
    (μ.map f).avg g = μ.avg (fun a => g (f a)) := by
  simp only [avg_eq]
  exact iConvexComb_map _ _ _

@[simp] theorem avg_bind (μ : Law A) (ν : A → Law B) (g : B → M) :
    (μ.bind ν).avg g = μ.avg (fun a => (ν a).avg g) := by
  simp only [avg_eq]
  exact (iConvexComb_assoc _ _ _).symm
end

@[simp] theorem weight_bind (μ : Law A) (ν : A → Law B) (b : B) :
    (μ.bind ν).weight b = μ.avg (fun a => (ν a).weight b) := by
  classical
  simp only [weight_eq, avg_bind]

@[simp] theorem supp_single (a : A) : (single a).supp = {a} := by
  classical
  ext x
  simp [mem_supp, weight_eq, eq_comm]

@[simp] theorem mem_supp_bind {μ : Law A} {ν : A → Law B} {b : B} :
    b ∈ (μ.bind ν).supp ↔ ∃ a ∈ μ.supp, b ∈ (ν a).supp := by
  simp only [mem_supp_pos, weight_bind]
  rw [avg_pos_iff _ (fun _ _ => nonneg ..)]
  simp only [mem_supp_pos]

@[simp] theorem mem_supp_map {μ : Law A} {f : A → B} {b : B} :
    b ∈ (μ.map f).supp ↔ ∃ a ∈ μ.supp, f a = b := by
  have e : μ.map f = μ.bind (fun a => single (f a)) := ext_avg fun _ => by simp
  simp [e, eq_comm]

theorem weight_map_of_injective (μ : Law A) {f : A → B}
    (h : Function.Injective f) (a : A) :
    (μ.map f).weight (f a) = μ.weight a := by
  classical
  simp only [weight_eq, avg_map, h.eq_iff]

@[simp] theorem map_map (μ : Law A) (f : A → B) (g : B → C) :
    (μ.map f).map g = μ.map (fun a => g (f a)) :=
  μ.toSimplex.map_map ..

theorem map_congr {μ : Law A} {f g : A → B}
    (h : ∀ a ∈ μ.supp, f a = g a) : μ.map f = μ.map g :=
  ext_avg fun _ => by
    rw [avg_map, avg_map]
    exact avg_congr fun a ha => by rw [h a ha]

@[simp] theorem map_id (μ : Law A) : μ.map (fun a => a) = μ :=
  μ.toSimplex.map_id

/-! ### Explicit weights -/

def ofWeights (s : Finset A) (w : A → ℝ) (hs : ∀ a, w a ≠ 0 → a ∈ s)
    (hw : ∀ a, 0 ≤ w a) (ht : ∑ a ∈ s, w a = 1) : Law A :=
  StdSimplex.mk (Finsupp.onFinset s w hs) hw (by
    exact (Finsupp.sum_onFinset _ _ _ (fun _ r => r) (fun _ _ => rfl)).trans ht)

@[simp] theorem weight_ofWeights (s : Finset A) (w : A → ℝ) (hs hw ht) (a : A) :
    (ofWeights s w hs hw ht).weight a = w a := rfl

section Tilt
variable (μ : Law A) (w : A → ℝ) (hw : ∀ a ∈ μ.supp, 0 ≤ w a) (h : 0 < μ.avg w)

include hw h

/-- Reweight and normalize. -/
def tilt : Law A :=
  ofWeights μ.supp (fun a => μ.weight a * w a / μ.avg w)
    (fun _ ha => mem_supp.mpr fun e => ha (by rw [e, zero_mul, zero_div]))
    (fun a => by
      rcases eq_or_ne (μ.weight a) 0 with e|e
      · rw [e, zero_mul, zero_div]
      · exact div_nonneg (mul_nonneg (μ.nonneg _) (hw a (mem_supp.mpr e))) h.le)
    (by simp only [div_eq_mul_inv, ← sum_mul]; exact mul_inv_cancel₀ h.ne')

@[simp] theorem weight_tilt (a : A) :
    (μ.tilt w hw h).weight a = μ.weight a * w a / μ.avg w := rfl

@[simp] theorem mem_supp_tilt {a : A} :
    a ∈ (μ.tilt w hw h).supp ↔ a ∈ μ.supp ∧ w a ≠ 0 := by
  simp [mem_supp, h.ne']

theorem avg_tilt (f : A → M) :
    (μ.tilt w hw h).avg f = (μ.avg w)⁻¹ • μ.avg (fun a => w a • f a) := by
  rw [avg_eq_sum _ _ (s := μ.supp) (fun _ ha => ((mem_supp_tilt ..).mp ha).1),
    avg_eq_sum (M := M) μ _ (s := μ.supp) (Subset.refl _), smul_sum]
  simp only [weight_tilt, smul_smul, div_eq_mul_inv, mul_comm _ (μ.avg w)⁻¹]

theorem smul_avg_tilt (f : A → M) :
    μ.avg w • (μ.tilt w hw h).avg f = μ.avg (fun a => w a • f a) := by
  rw [avg_tilt, smul_inv_smul₀ h.ne']

end Tilt

open Classical in
def uniformOn (s : Finset A) (hs : s.Nonempty) : Law A :=
  ofWeights s (fun a => if a ∈ s then (#s : ℝ)⁻¹ else 0)
    (fun _ h => by_contra fun hn => h (ite_eq_right hn))
    (fun _ => by split <;> positivity)
    (by
      rw [sum_congr rfl (g := fun _ => (#s : ℝ)⁻¹) (fun _ ha => ite_eq_left ha),
        sum_const, nsmul_eq_mul, mul_inv_cancel₀]
      exact_mod_cast (card_pos.mpr hs).ne')

theorem weight_uniformOn (s : Finset A) (hs : s.Nonempty) (a : A) [Decidable (a ∈ s)] :
    (uniformOn s hs).weight a = if a ∈ s then (#s : ℝ)⁻¹ else 0 := by
  simp only [uniformOn, weight_ofWeights]
  congr

@[simp] theorem supp_uniformOn (s : Finset A) (hs : s.Nonempty) :
    (uniformOn s hs).supp = s := by
  classical
  ext
  simp [mem_supp, weight_uniformOn, (card_pos.mpr hs).ne']

theorem avg_uniformOn (s : Finset A) (hs : s.Nonempty) (f : A → M) :
    (uniformOn s hs).avg f = (#s : ℝ)⁻¹ • ∑ a ∈ s, f a := by
  classical
  rw [avg, supp_uniformOn, smul_sum]
  exact sum_congr rfl (fun _ ha => by rw [weight_uniformOn, ite_eq_left ha])

section
variable [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

variable (A) in
def uniform : Law A := uniformOn univ univ_nonempty

@[simp] theorem weight_uniform (a : A) :
    (uniform A).weight a = (Fintype.card A : ℝ)⁻¹ := by
  classical
  simp [uniform, weight_uniformOn]

@[simp] theorem supp_uniform : (uniform A).supp = univ := supp_uniformOn ..

theorem avg_uniform (f : A → M) :
    (uniform A).avg f = (Fintype.card A : ℝ)⁻¹ • ∑ a, f a := by
  simp [uniform, avg_uniformOn]

theorem uniform_map (e : A ≃ B) : (uniform A).map e = uniform B := by
  apply Law.ext; rintro b
  obtain ⟨a,rfl⟩ := e.surjective b
  rw [weight_map_of_injective _ e.injective, weight_uniform, weight_uniform, Fintype.card_congr e]

theorem avg_equiv (e : A ≃ B) (f : B → M) :
    (uniform A).avg (fun a => f (e a)) = (uniform B).avg f := by
  rw [← uniform_map e, avg_map]
end

/-! ### Independent laws -/

def prod (μ : Law A) (ν : Law B) : Law (A × B) :=
  μ.bind fun a => ν.map (Prod.mk a)

theorem avg_prod (μ : Law A) (ν : Law B) (f : A × B → M) :
    (μ.prod ν).avg f = μ.avg fun a => ν.avg fun b => f (a,b) := by
  simp only [prod, avg_bind, avg_map]

@[simp] theorem weight_prod (μ : Law A) (ν : Law B) (x : A × B) :
    (μ.prod ν).weight x = μ.weight x.1 * ν.weight x.2 := by
  classical
  obtain ⟨a,b⟩ := x
  have h (i : A) (j : B) : (if (i,j) = (a,b) then (1:ℝ) else 0) =
      (if i = a then 1 else 0) * (if j = b then 1 else 0) := by
    by_cases i = a <;> simp [*]
  simp only [weight_eq, avg_prod, h]
  rw [← avg_mul_const]
  refine avg_congr fun _ _ => ?_
  rw [← avg_const_mul]

@[simp] theorem supp_prod (μ : Law A) (ν : Law B) :
    (μ.prod ν).supp = μ.supp ×ˢ ν.supp := by
  ext
  simp [mem_supp]

theorem map_equiv_eq (μ : Law A) (ν : Law B) (e : A ≃ B)
    (h : ∀ a, μ.weight a = ν.weight (e a)) :
    μ.map e = ν := by
  apply Law.ext; rintro b
  obtain ⟨a,rfl⟩ := e.surjective b
  rw [weight_map_of_injective _ e.injective, h]

section Independent
variable [Fintype ι]

section Pi
variable {X Y : ι → Type*}

open Classical in
def pi (μ : ∀ i, Law (X i)) : Law (∀ i, X i) :=
  ofWeights (Fintype.piFinset (fun i => (μ i).supp)) (fun x => ∏ i, (μ i).weight (x i))
    (fun _ h => Fintype.mem_piFinset.mpr fun i =>
      mem_supp.mpr (prod_ne_zero_iff.mp h i (mem_univ _)))
    (fun _ => prod_nonneg (fun _ _ => nonneg ..))
    (by rw [← prod_univ_sum]; simp [total])

@[simp] theorem weight_pi (μ : ∀ i, Law (X i)) (x : ∀ i, X i) :
    (pi μ).weight x = ∏ i, (μ i).weight (x i) := rfl

@[simp] theorem mem_supp_pi {μ : ∀ i, Law (X i)} {x : ∀ i, X i} :
    x ∈ (pi μ).supp ↔ ∀ i, x i ∈ (μ i).supp := by
  simp only [mem_supp, weight_pi, prod_ne_zero_iff, mem_univ, forall_true_left]

theorem supp_pi [DecidableEq ι] (μ : ∀ i, Law (X i)) :
    (pi μ).supp = Fintype.piFinset (fun i => (μ i).supp) := by
  ext
  simp

theorem pi_avg_prod {R : Type*} [CommSemiring R] [Module ℝ R]
    [IsScalarTower ℝ R R] [SMulCommClass ℝ R R]
    (μ : ∀ i, Law (X i)) (f : ∀ i, X i → R) :
    (pi μ).avg (fun x => ∏ i, f i (x i)) =
      ∏ i, (μ i).avg (f i) := by
  classical
  simp only [avg, supp_pi, weight_pi, prod_univ_sum, prod_smul]

theorem eq_pi (ν : Law (∀ i, X i)) (μ : ∀ i, Law (X i))
    (h : ∀ f : ∀ i, X i → ℝ, ν.avg (fun x => ∏ i, f i (x i)) =
      ∏ i, (μ i).avg (f i)) :
    ν = pi μ := by
  classical
  apply Law.ext; rintro x
  rw [weight_pi, weight_eq ν]
  simp_rw [weight_eq (μ _), ← h]
  exact avg_congr fun _ _ => by simp [prod_boole, funext_iff]

theorem pi_map (μ : ∀ i, Law (X i)) (f : ∀ i, X i → Y i) :
    (pi μ).map (fun x i => f i (x i)) = pi (fun i => (μ i).map (f i)) := by
  refine eq_pi _ _ fun g => ?_
  simp only [avg_map]
  exact pi_avg_prod μ (fun i x => g i (f i x))

theorem pi_bind (μ : ∀ i, Law (X i)) (ν : ∀ i, X i → Law (Y i)) :
    (pi μ).bind (fun x => pi (fun i => ν i (x i))) =
      pi (fun i => (μ i).bind (ν i)) := by
  refine eq_pi _ _ fun f => ?_
  simp only [avg_bind]
  rw [← pi_avg_prod μ (fun i x => (ν i x).avg (f i))]
  exact avg_congr fun _ _ => pi_avg_prod _ _

end Pi

variable {κ : Type*} [Fintype κ]

theorem pi_swap {X : ι → κ → Type*} (μ : ∀ i j, Law (X i j)) :
    (pi (fun i => pi (μ i))).map (fun x j i => x i j) = pi (fun j => pi (fun i => μ i j)) := by
  refine map_equiv_eq _ _ (Equiv.piComm X) fun x => ?_
  simp only [weight_pi]
  rw [prod_comm]
  rfl

theorem pi_reindex (μ : ι → Law A) {e : κ → ι} (h : Function.Injective e) :
    (pi μ).map (fun x j => x (e j)) = pi (fun j => μ (e j)) := by
  classical
  refine eq_pi _ _ fun f => ?_
  rw [avg_map]
  let g := Function.extend e f (fun _ _ => (1 : ℝ))
  have ge j : g (e j) = f j := h.extend_apply ..
  have g1 i (hi : i ∉ univ.image e) : g i = fun _ => 1 :=
    Function.extend_apply' _ _ _ (by simpa using hi)
  rw [show (fun x : ι → A => ∏ j, f j (x (e j))) = (fun x => ∏ i, g i (x i)) from ?_,
    pi_avg_prod]
  · rw [← prod_subset (subset_univ (univ.image e))
        (fun i _ hi => by rw [g1 i hi, avg_const]),
      prod_image h.injOn]
    simp_rw [ge]
  · funext x
    symm
    rw [← prod_subset (subset_univ (univ.image e)) (fun i _ hi => by rw [g1 i hi]),
      prod_image h.injOn]
    simp_rw [ge]

theorem pi_proj {X : ι → Type*} (μ : ∀ i, Law (X i)) (i : ι) :
    (pi μ).map (fun x => x i) = μ i := by
  classical
  refine ext_avg fun f => ?_
  let g : ∀ j, X j → ℝ := Pi.mulSingle i f
  have gi : g i = f := by simp [g]
  have gj j (h : j ≠ i) : g j = fun _ => 1 := Pi.mulSingle_eq_of_ne h _
  rw [avg_map, show (fun x : ∀ j, X j => f (x i)) = (fun x => ∏ j, g j (x j)) from ?_,
    pi_avg_prod, prod_eq_single_of_mem i (mem_univ _)
      (fun j _ hj => by rw [gj j hj, avg_const]), gi]
  funext x
  rw [prod_eq_single_of_mem i (mem_univ _) (fun j _ hj => by rw [gj j hj]), gi]

/-- Law of `n` iid samples. -/
def iid (μ : Law A) (n : ℕ) : Law (Fin n → A) := pi (fun _ => μ)

@[simp] theorem weight_iid (μ : Law A) {n : ℕ} (x : Fin n → A) :
    (μ.iid n).weight x = ∏ i, μ.weight (x i) := rfl

@[simp] theorem mem_supp_iid {μ : Law A} {n : ℕ} {x : Fin n → A} :
    x ∈ (μ.iid n).supp ↔ ∀ i, x i ∈ μ.supp :=
  mem_supp_pi

@[simp] theorem avg_iid_zero (μ : Law A) (f : (Fin 0 → A) → M) :
    (μ.iid 0).avg f = f Fin.elim0 := by
  exact (avg_congr (fun _ _ => congrArg f (Subsingleton.elim ..))).trans (avg_const ..)

theorem avg_iid_succ (μ : Law A) {n : ℕ} (f : (Fin (n+1) → A) → M) :
    (μ.iid (n+1)).avg f = μ.avg fun a => (μ.iid n).avg fun x => f (Fin.cons a x) := by
  have e : (μ.prod (μ.iid n)).map (fun x => Fin.cons x.1 x.2) = μ.iid (n+1) := by
    refine map_equiv_eq _ _ (Fin.consEquiv (fun _ => A)) fun x => ?_
    simp [Fin.prod_univ_succ]
  rw [← e, avg_map, avg_prod]

theorem avg_iid_add (μ : Law A) (m n : ℕ) (f : (Fin (m+n) → A) → M) :
    (μ.iid (m+n)).avg f = (μ.iid m).avg fun x => (μ.iid n).avg fun y => f (Fin.append x y) := by
  have e : ((μ.iid m).prod (μ.iid n)).map (fun x => Fin.append x.1 x.2) = μ.iid (m+n) := by
    refine map_equiv_eq _ _ (Fin.appendEquiv m n) fun x => ?_
    simp [Fin.prod_univ_add]
  rw [← e, avg_map, avg_prod]

theorem iid_map (μ : Law A) (n : ℕ) (f : A → B) :
    (μ.map f).iid n = (μ.iid n).map (fun x i => f (x i)) :=
  (pi_map _ _).symm

end Independent

/-! ### Event probabilities -/

open Classical in
def prob (μ : Law A) (p : A → Prop) : ℝ :=
  μ.avg (fun a => if p a then 1 else 0)

theorem prob_eq (μ : Law A) (p : A → Prop) [DecidablePred p] :
    μ.prob p = μ.avg (fun a => if p a then 1 else 0) := by
  unfold prob
  exact avg_congr fun _ _ => by split <;> simp [*]

theorem prob_sum (μ : Law A) (p : A → Prop) [DecidablePred p] :
    μ.prob p = ∑ a ∈ μ.supp.filter p, μ.weight a := by
  simp [prob_eq, avg, mul_ite, sum_filter]

theorem prob_nonneg (μ : Law A) (p : A → Prop) : 0 ≤ μ.prob p := by
  classical
  rw [prob_eq]
  exact μ.avg_nonneg (fun _ _ => by split <;> norm_num)

theorem prob_le_one (μ : Law A) (p : A → Prop) : μ.prob p ≤ 1 := by
  classical
  rw [prob_eq]
  exact μ.avg_le (fun _ _ => by split <;> norm_num)

theorem prob_mono (μ : Law A) {p q : A → Prop}
    (h : ∀ a ∈ μ.supp, p a → q a) : μ.prob p ≤ μ.prob q := by
  classical
  rw [prob_eq, prob_eq]
  refine μ.avg_mono fun a ha => ?_
  by_cases hp : p a
  · simp [hp, h a ha hp]
  · rw [ite_eq_right hp]
    split <;> norm_num

theorem prob_pos (μ : Law A) (p : A → Prop) :
    0 < μ.prob p ↔ ∃ a ∈ μ.supp, p a := by
  classical
  rw [prob_eq, avg_pos_iff _ (by intros; split <;> norm_num)]
  exact exists_congr fun a => and_congr_right fun _ => by split <;> simp [*]

theorem prob_not (μ : Law A) (p : A → Prop) :
    μ.prob (fun a => ¬ p a) = 1 - μ.prob p := by
  classical
  rw [eq_sub_iff_add_eq, prob_eq, prob_eq, ← avg_add]
  exact (avg_congr (fun a _ => by by_cases p a <;> simp [*])).trans (μ.avg_const 1)

@[simp] theorem prob_eq_weight (μ : Law A) (a : A) :
    μ.prob (· = a) = μ.weight a := by
  classical
  rw [prob_eq, weight_eq]

@[simp] theorem prob_map (μ : Law A) (f : A → B) (p : B → Prop) :
    (μ.map f).prob p = μ.prob (fun a => p (f a)) := by
  simp [prob]

@[simp] theorem prob_bind (μ : Law A) (ν : A → Law B) (p : B → Prop) :
    (μ.bind ν).prob p = μ.avg (fun a => (ν a).prob p) := by
  simp [prob]

theorem weight_map (μ : Law A) (f : A → B) (b : B) :
    (μ.map f).weight b = μ.prob (fun a => f a = b) := by
  rw [← prob_eq_weight, prob_map]

theorem prob_markov (μ : Law A) (p : A → Prop) {f : A → ℝ}
    (hf : ∀ a ∈ μ.supp, 0 ≤ f a) (c : ℝ)
    (h : ∀ a ∈ μ.supp, p a → c ≤ f a) :
    μ.prob p * c ≤ μ.avg f := by
  classical
  rw [prob_eq, ← avg_mul_const]
  refine μ.avg_mono fun a ha => ?_
  split
  · rename_i hp; simpa using h a ha hp
  · simpa using hf a ha

theorem union_bound (μ : Law A) {p : A → Prop} (s : Finset ι) (q : ι → A → Prop)
    (h : ∀ a ∈ μ.supp, p a → ∃ i ∈ s, q i a) :
    μ.prob p ≤ ∑ i ∈ s, μ.prob (q i) := by
  classical
  let f a i : ℝ := if q i a then 1 else 0
  have nonneg a i : 0 ≤ f a i := by unfold f; split <;> norm_num
  simp only [prob_eq]
  rw [← avg_sum μ s f]
  refine μ.avg_mono fun a ha => ?_
  split
  · rename_i hp
    obtain ⟨i,hi,hq⟩ := h a ha hp
    simpa [f,hq] using single_le_sum (fun j _ => nonneg a j) hi
  · exact sum_nonneg fun _ _ => nonneg _ _

theorem prob_uniformOn (s : Finset A) (hs : s.Nonempty) (p : A → Prop) [DecidablePred p] :
    (uniformOn s hs).prob p = (#(s.filter p) : ℝ) / #s := by
  rw [prob_eq, avg_uniformOn, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
    smul_eq_mul, div_eq_mul_inv, mul_comm]

/-! ### Conditioning -/

open Classical in
def given (μ : Law A) (p : A → Prop) (hp : 0 < μ.prob p) : Law A :=
  μ.tilt (fun a => if p a then 1 else 0) (fun _ _ => by split <;> norm_num) hp

variable (μ : Law A) (p : A → Prop) (hp : 0 < μ.prob p)

theorem weight_given (a : A) [Decidable (p a)] :
    (μ.given p hp).weight a = (if p a then μ.weight a else 0) / μ.prob p := by
  erw [given, weight_tilt]
  change _ / μ.prob p = _
  by_cases p a <;> simp [*]

@[simp] theorem mem_supp_given {a : A} :
    a ∈ (μ.given p hp).supp ↔ a ∈ μ.supp ∧ p a := by
  classical
  exact (mem_supp_tilt μ (fun x => if p x then 1 else 0) _
    (show 0 < μ.avg (fun x => if p x then 1 else 0) from hp)).trans
    (by by_cases h : p a <;> simp [h])

theorem smul_avg_given [DecidablePred p] (f : A → M) :
    μ.prob p • (μ.given p hp).avg f = μ.avg (fun a => if p a then f a else 0) := by
  erw [given, prob, smul_avg_tilt]
  exact avg_congr fun a _ => by by_cases p a <;> simp [*]

theorem given_eq_restrict (h : ∃ a ∈ {a | p a}, μ.toSimplex.weights a ≠ 0) :
    (μ.given p hp).toSimplex = μ.toSimplex.restrict {a | p a} h := by
  classical
  ext a
  rw [StdSimplex.weights_restrict, Finsupp.sum_filter_index, Finsupp.support_filter,
    Finsupp.smul_apply, Finsupp.filter_apply]
  change (μ.given p hp).weight a = _
  rw [weight_given, prob_sum, div_eq_mul_inv, mul_comm]
  rfl

theorem norm_avg_given_sub {P : Type*} [SeminormedAddCommGroup P] [NormedSpace ℝ P]
    {f : A → P} {r : ℝ} (h : ∀ a ∈ μ.supp, ‖f a‖ ≤ r) :
    ‖(μ.given p hp).avg f - μ.avg f‖ ≤ 2 * (1 - μ.prob p) * r := by
  classical
  let x := (μ.given p hp).avg f
  have hx : ‖x‖ ≤ r := norm_avg_le _ (fun a ha => h a ((mem_supp_given ..).mp ha).1)
  have h0 : μ.avg (fun a => if p a then x - f a else 0) = 0 := by
    rw [← smul_avg_given μ p hp, avg_sub, avg_const]
    simp [x]
  calc
    _ = ‖μ.avg (fun a => if ¬p a then x - f a else 0)‖ := by
      congr 1
      calc
        _ = μ.avg (fun a => x - f a) := by rw [avg_sub, avg_const]
        _ = μ.avg (fun a => if p a then x - f a else 0) +
              μ.avg (fun a => if ¬p a then x - f a else 0) := by
            rw [← avg_add]
            exact avg_congr fun a _ => by by_cases p a <;> simp [*]
        _ = _ := by rw [h0, zero_add]
    _ ≤ _ := by
      rw [← prob_not, mul_comm 2, mul_assoc, prob_eq, ← avg_mul_const]
      refine (norm_avg ..).trans (μ.avg_mono fun a ha => ?_)
      split
      · rw [one_mul, two_mul]
        exact (norm_sub_le ..).trans (add_le_add hx (h a ha))
      · simp

end Law
end OAI.NumberTheory.Transcendence.MixedTate.Interpolation

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.DiskExit.Approximation
section

/-!
# Holomorphic exit disks

A holomorphic disk with nearly maximal boundary second moment has small
root mean square distance to the complement along its boundary. This applies
to bounded planar domains and to domains with a suitable moment bound.
-/

section
noncomputable section

open Metric Set Real

namespace OAI.NumberTheory.Transcendence.Schanuel.DiskExit

/-- Approximation from above on circle by real part. -/
def Approx : Prop :=
  ∀ h : ℂ → ℝ, ContinuousOn h (sphere 0 1) → ∀ ε : ℝ, 0 < ε →
  ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall 0 1) ∧
    ∀ z ∈ sphere 0 1, h z ≤ (g z).re ∧ (g z).re ≤ h z + ε

private theorem bulge (ha : Approx) {r : ℂ → ℝ} (cr : ContinuousOn r (sphere 0 1))
    (hr : ∀ z ∈ sphere 0 1, 0 < r z) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall 0 1) ∧ g 0 = 0 ∧
      ∀ z ∈ sphere 0 1, r z ≤ ‖g z‖ ∧ ‖g z‖ ≤ 2 * r z := by
  obtain ⟨p, hp, hp'⟩ := ha (fun z => log (r z))
    (cr.log fun z hz => (hr z hz).ne') (log 2) (log_pos (by norm_num))
  refine ⟨fun z => z * Complex.exp (p z), ?_, by simp, ?_⟩
  · exact fun z hz => analyticAt_id.mul (hp z hz).cexp
  · intro z hz
    rw [norm_mul, Complex.norm_exp, mem_sphere_zero_iff_norm.1 hz, one_mul]
    have h₁ := exp_le_exp.2 (hp' z hz).1
    have h₂ := exp_le_exp.2 (hp' z hz).2
    rw [exp_add, exp_log (hr z hz), exp_log (by norm_num : (0:ℝ) < 2)] at h₂
    rw [exp_log (hr z hz)] at h₁
    exact ⟨h₁, h₂.trans_eq (mul_comm ..)⟩

/-- Boundary bulges do not leave the domain, by maximum modulus. -/
private theorem perturb {U : Set ℂ} {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1))
    (hg : AnalyticOnNhd ℂ g (closedBall 0 1))
    (hfU : MapsTo f (closedBall 0 1) U)
    (h : ∀ z ∈ sphere 0 1, ‖g z‖ ≤ 2 * (infDist (f z) Uᶜ / 4)) :
    MapsTo (fun z => f z + g z) (closedBall 0 1) U := by
  intro z hz
  by_contra hz'
  let a := f z + g z
  have ha : a ∈ Uᶜ := hz'
  have hp y (hy : y ∈ closedBall 0 1) : 0 < ‖f y - a‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_of_not_mem (hfU hy) ha))
  have : ‖g z / (f z - a)‖ ≤ 1 / 2 := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le
      (f := fun y => g y / (f y - a)) isBounded_closedBall ?_ ?_ (subset_closure hz)
    · apply DifferentiableOn.diffContOnCl
      rw [isClosed_closedBall.closure_eq]
      exact (hg.div (hf.sub analyticOnNhd_const)
        fun y hy => norm_pos_iff.mp (hp y hy)).differentiableOn
    · intro y hy
      replace hy := frontier_closedBall_subset_sphere hy
      have hy' : infDist (f y) Uᶜ ≤ dist (f y) a := infDist_le_dist_of_mem ha
      rw [dist_eq_norm] at hy'
      rw [norm_div, div_le_iff₀ (hp y (sphere_subset_closedBall hy))]
      linarith [h y hy]
  rw [norm_div, div_le_iff₀ (hp z hz)] at this
  have : ‖f z - a‖ = ‖g z‖ := by simp [a]
  linarith [hp z hz]
set_option maxHeartbeats 1000000 in
private theorem para (x : ℂ) (f g : ℂ → ℂ) (r : ℂ → ℝ)
    (hf : ContinuousOn f (sphere 0 1)) (hg : ContinuousOn g (sphere 0 1))
    (hr : ContinuousOn r (sphere 0 1))
    (h : ∀ z ∈ sphere 0 1, 0 ≤ r z ∧ r z / 4 ≤ ‖g z‖) :
    2 * circleAverage (fun z => ‖f z - x‖ ^ 2) 0 1 +
        (1 / 8) * circleAverage (fun z => r z ^ 2) 0 1 ≤
    circleAverage (fun z => ‖f z + g z - x‖ ^ 2) 0 1 +
      circleAverage (fun z => ‖f z + -g z - x‖ ^ 2) 0 1 := by
  have scale (a : ℝ) (p : ℂ → ℝ) :
      a * circleAverage p 0 1 = circleAverage (fun z => a * p z) 0 1 := by
    simpa only [smul_eq_mul] using
      (show a • circleAverage p 0 1 = circleAverage (fun z => a • p z) 0 1
       from circleAverage_fun_smul.symm)
  have c1 : ContinuousOn (fun z => 2 * ‖f z - x‖ ^ 2) (sphere 0 1) :=
    continuousOn_const.mul ((hf.sub continuousOn_const).norm.pow 2)
  have c2 : ContinuousOn (fun z => (1 / 8) * r z ^ 2) (sphere 0 1) :=
    continuousOn_const.mul (hr.pow 2)
  have c3 : ContinuousOn (fun z => ‖f z + g z - x‖ ^ 2) (sphere 0 1) :=
    ((hf.add hg).sub continuousOn_const).norm.pow 2
  have c4 : ContinuousOn (fun z => ‖f z + -g z - x‖ ^ 2) (sphere 0 1) :=
    ((hf.add hg.neg).sub continuousOn_const).norm.pow 2
  rw [scale, scale, ← circleAverage_fun_add (c1.circleIntegrable zero_le_one)
      (c2.circleIntegrable zero_le_one), ← circleAverage_fun_add (c3.circleIntegrable zero_le_one)
      (c4.circleIntegrable zero_le_one)]
  · refine circleAverage_mono ((c1.add c2).circleIntegrable zero_le_one)
      ((c3.add c4).circleIntegrable zero_le_one) ?_
    · rw [abs_one]




      intro z hz
      rw [add_sub_right_comm, add_sub_right_comm (f z) (-g z), ← sub_eq_add_neg,
        parallelogram_law_with_norm ℂ]
      nlinarith [pow_le_pow_left₀ (div_nonneg (h z hz).1 (by norm_num)) (h z hz).2 2]


/-- General disk exit lemma. A bound on the boundary second moments
implies the existence of disks with arbitrarily small mean squared
distance from the domain complement on their boundary. -/
theorem Approx.escape (ha : Approx) {U : Set ℂ} (ho : IsOpen U)
    (hu : Uᶜ.Nonempty) (x : ℂ) (hx : x ∈ U) (C : ℝ)
    (hC : ∀ f : ℂ → ℂ, AnalyticOnNhd ℂ f (closedBall 0 1) → f 0 = x →
      MapsTo f (closedBall 0 1) U →
      circleAverage (fun z => ‖f z - x‖ ^ 2) 0 1 ≤ C)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (closedBall 0 1) ∧ f 0 = x ∧
      MapsTo f (closedBall 0 1) U ∧
      circleAverage (fun z => infDist (f z) Uᶜ ^ 2) 0 1 < ε := by
  let S := (fun f => circleAverage (fun z => ‖f z - x‖ ^ 2) 0 1) ''
    {f : ℂ → ℂ | AnalyticOnNhd ℂ f (closedBall 0 1) ∧ f 0 = x ∧
      MapsTo f (closedBall 0 1) U}
  have Sne : S.Nonempty :=
    .image _ ⟨fun _ => x, analyticOnNhd_const, rfl, fun _ _ => hx⟩
  have Sb : BddAbove S := ⟨C, by
    rintro _ ⟨f, ⟨h₁, h₂, h₃⟩, rfl⟩
    exact hC f h₁ h₂ h₃⟩
  obtain ⟨_, ⟨f, ⟨hf, hf0, hfU⟩, rfl⟩, h⟩ :=
    exists_lt_of_lt_csSup Sne (sub_lt_self _ (show 0 < ε / 16 by positivity))
  refine ⟨f, hf, hf0, hfU, ?_⟩
  have c := hf.continuousOn.mono sphere_subset_closedBall
  have d : ContinuousOn (fun z => infDist (f z) Uᶜ) (sphere 0 1) :=
    (continuous_infDist_pt _).comp_continuousOn c
  obtain ⟨g, hg, hg0, hb⟩ := bulge ha (d.div_const 4) fun z hz =>
    div_pos ((ho.isClosed_compl.notMem_iff_infDist_pos hu).mp
      (not_not_intro (hfU (sphere_subset_closedBall hz)))) (by norm_num)
  have bound (p : ℂ → ℂ) (hp : AnalyticOnNhd ℂ p (closedBall 0 1))
      (hp0 : p 0 = 0) (hp' : ∀ z, ‖p z‖ = ‖g z‖) :
      circleAverage (fun z => ‖f z + p z - x‖ ^ 2) 0 1 ≤ sSup S := by
    refine le_csSup Sb ⟨_, ⟨hf.add hp, ?_, perturb hf hp hfU ?_⟩, rfl⟩
    · simp [hf0, hp0]
    · exact fun z hz => (hp' z).trans_le (hb z hz).2
  have hpara := para x f g _ c
    (hg.continuousOn.mono sphere_subset_closedBall) d
    fun z hz => ⟨infDist_nonneg, (hb z hz).1⟩
  linarith [bound g hg hg0 (fun _ => rfl),
    bound (fun z => -g z) hg.neg (by simp [hg0]) (fun z => norm_neg _)]

/-- Bounded-domain case. -/
theorem Approx.escape_of_bounded (ha : Approx) {U : Set ℂ} (ho : IsOpen U)
    (hb : Bornology.IsBounded U) (x : ℂ) (hx : x ∈ U) (ε : ℝ) (hε : 0 < ε) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (closedBall 0 1) ∧ f 0 = x ∧
      MapsTo f (closedBall 0 1) U ∧
      circleAverage (fun z => infDist (f z) Uᶜ ^ 2) 0 1 < ε := by
  obtain ⟨r, hr⟩ := hb.subset_closedBall x
  refine ha.escape ho ?_ x hx (r^2) ?_ ε hε
  · refine ⟨x + ((r + 1 : ℝ) : ℂ), fun h => ?_⟩
    have := mem_closedBall.mp (hr h)
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] at this
    linarith [le_abs_self (r + 1)]
  · intro f hf _ hU
    have c := (hf.continuousOn.mono sphere_subset_closedBall).sub
      (continuousOn_const (c := x))
    refine circleAverage_mono_on_of_le_circle
      ((c.norm.pow (2 : ℕ)).circleIntegrable zero_le_one) ?_
    rw [abs_one]
    intro z hz
    exact pow_le_pow_left₀ (norm_nonneg _) (by
      rw [← dist_eq_norm]; exact hr (hU (sphere_subset_closedBall hz))) _

open InnerProductSpace
open scoped ComplexConjugate

/-- Quadratic correction identity. -/
private theorem correction (a : ℝ) (w x : ℂ) :
    a * 2 * w.im ^ 2 +
      ((a : ℂ) * (w ^ 2 - 2 * w * conj x) + ((a * ‖x‖ ^ 2 : ℝ) : ℂ)).re =
      a * ‖w - x‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, pow_two w, Complex.conj_re, Complex.conj_im,
    Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- The boundary displacement second-moment bound from a potential. -/
theorem secondMoment {f F : ℂ → ℂ} {x : ℂ} {Y M : ℝ} (hY : 0 < Y)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (hfx : f 0 = x)
    (hF : Differentiable ℂ F)
    (hb : ∀ z ∈ closedBall 0 1,
      F (f z) ≠ 0 ∧ |log ‖F (f z)‖ - π * (f z).im ^ 2 / Y| ≤ M) :
    circleAverage (fun z => ‖f z - x‖ ^ 2) 0 1 ≤ (4 / π) * Y * M := by
  let a := π / (2 * Y)
  let p (w : ℂ) :=
    (a : ℂ) * (w ^ 2 - 2 * w * conj x) + ((a * ‖x‖ ^ 2 : ℝ) : ℂ)
  have hp (w : ℂ) : AnalyticAt ℂ p w := by dsimp [p]; fun_prop
  let H z := log ‖F (f z)‖ + (p (f z)).re
  have hH : HarmonicOnNhd H (closedBall 0 1) := by
    intro z hz
    exact (((hF.analyticAt (f z)).comp (hf z hz)).harmonicAt_log_norm
      (hb z hz).1).add (((hp _).comp (hf z hz)).harmonicAt_re)
  have gap z (hz : z ∈ closedBall 0 1) :
      |H z - a * ‖f z - x‖ ^ 2| ≤ M := by
    dsimp [H]
    rw [← correction, add_sub_add_right_eq_sub]
    convert (hb z hz).2 using 4
    dsimp [a]
    ring
  have cH := (hH.continuousOn.mono sphere_subset_closedBall)
  have : 0 < a := by dsimp [a]; positivity
  apply le_of_mul_le_mul_left _ this
  calc
    _ = circleAverage (fun z => a • (‖f z - x‖ ^ 2)) 0 1 := by
      rw [circleAverage_fun_smul]
      rfl
    _ ≤ circleAverage (fun z => H z + M) 0 1 := by
      have cf := hf.continuousOn.mono sphere_subset_closedBall
      apply circleAverage_mono
      · apply ContinuousOn.circleIntegrable zero_le_one; fun_prop
      · apply ContinuousOn.circleIntegrable zero_le_one; fun_prop
      · rw [abs_one]
        intro z hz
        rw [smul_eq_mul]
        linarith [(abs_le.mp (gap z (sphere_subset_closedBall hz))).1]
    _ = H 0 + M := by
      rw [circleAverage_fun_add (cH.circleIntegrable zero_le_one)
        (continuousOn_const.circleIntegrable zero_le_one),
        InnerProductSpace.HarmonicOnNhd.circleAverage_eq (by rwa [abs_one]), circleAverage_const]
    _ ≤ M + M := by
      apply add_le_add_left
      simpa [hfx] using (abs_le.mp (gap 0 (by simp))).2
    _ = _ := by
      dsimp [a]
      field_simp
      ring

variable {ι : Type*}

/-- Continuous penalty, ≥ 1 if not within distance `2r` of any knot. -/
def charge (knot : ι → ℂ) (r : ℝ) (x : ℂ) : ℝ :=
  (r^2)⁻¹ * (infDist x {y | r < infDist y (range knot)}ᶜ) ^ 2

theorem continuous_charge (knot : ι → ℂ) (r : ℝ) : Continuous (charge knot r) :=
  continuous_const.mul ((continuous_infDist_pt _).pow 2)

theorem charge_nonneg (knot : ι → ℂ) (r : ℝ) (x : ℂ) : 0 ≤ charge knot r x := by
  unfold charge
  positivity

private theorem has_hole [Nonempty ι] (knot : ι → ℂ) {r : ℝ} (hr : 0 < r) :
    Set.Nonempty {y | r < infDist y (range knot)}ᶜ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨knot i, fun h => hr.asymm (by
    simpa [infDist_zero_of_mem (mem_range_self i)]
      using (show r < infDist (knot i) (range knot) from h))⟩

theorem charge_lt [Nonempty ι] {knot : ι → ℂ} {r : ℝ} (hr : 0 < r) {x : ℂ}
    (h : charge knot r x < 1) : ∃ i, dist x (knot i) < 2 * r := by
  rw [charge, inv_mul_lt_iff₀ (by positivity), mul_one] at h
  replace h := lt_of_pow_lt_pow_left₀ 2 hr.le h
  obtain ⟨y, hy, hxy⟩ := (infDist_lt_iff (has_hole knot hr)).mp h
  have hy' : infDist y (range knot) ≤ r := le_of_not_gt hy
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := (infDist_lt_iff (range_nonempty knot)).mp
    (hy'.trans_lt (show r < 2 * r - dist x y by linarith))
  exact ⟨i, (dist_triangle x y _).trans_lt (by linarith)⟩

/-- DiskExit disks at hole radius `r`, with second-moment budget `B`. -/
def Disks (knot : ι → ℂ) (r B : ℝ) : Prop :=
  ∀ (x : ℂ) (ε : ℝ), 0 < ε →
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (closedBall 0 1) ∧ f 0 = x ∧
      (∀ z ∈ closedBall 0 1, ∀ i,
        min r (dist x (knot i)) ≤ dist (f z) (knot i)) ∧
      circleAverage (fun z => ‖f z - x‖ ^ 2) 0 1 ≤ B ∧
      circleAverage (fun z => charge knot r (f z)) 0 1 < ε

theorem Disks.mono {knot : ι → ℂ} {r B B' : ℝ} (h : Disks knot r B) (hb : B ≤ B') :
    Disks knot r B' := by
  intro x ε he
  obtain ⟨f, ha, h0, hmin, hB, hε⟩ := h x ε he
  exact ⟨f, ha, h0, hmin, hB.trans hb, hε⟩
set_option maxHeartbeats 1000000 in
theorem Approx.disks (ha : Approx) [Nonempty ι] {knot : ι → ℂ} {r Y M : ℝ}
    (hr : 0 < r) (hY : 0 < Y) (hM : 0 ≤ M) {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hb : ∀ w : ℂ, (∀ i, r ≤ dist w (knot i)) →
      F w ≠ 0 ∧ |log ‖F w‖ - π * w.im ^ 2 / Y| ≤ M) :
    Disks knot r ((4 / π) * Y * M) := by
  intro x ε hε
  let U := {w | r < infDist w (range knot)}
  by_cases hx : x ∈ U
  · have ho : IsOpen U := isOpen_lt continuous_const (continuous_infDist_pt _)
    have hu w (hw : w ∈ U) i : r ≤ dist w (knot i) :=
      le_trans (le_of_lt hw) (infDist_le_dist_of_mem (mem_range_self i))
    have bound f (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (hf0 : f 0 = x)
        (hfU : MapsTo f (closedBall 0 1) U) :=
      secondMoment hY hf hf0 hF fun z hz => hb (f z) (hu _ (hfU hz))
    obtain ⟨f, hf, hf0, hfU, hfε⟩ :=
      ha.escape ho (has_hole knot hr) x hx _ bound (r^2 * ε) (by positivity)
    refine ⟨f, hf, hf0, fun z hz i => (min_le_left ..).trans (hu _ (hfU hz) i),
      bound _ hf hf0 hfU, ?_⟩
    have e : circleAverage (fun z => charge knot r (f z)) 0 1 =
        (r^2)⁻¹ * circleAverage (fun z => (infDist (f z) Uᶜ)^2) 0 1 := by
      unfold charge
      simp only [← smul_eq_mul, circleAverage_fun_smul]
      rfl
    rw [e, inv_mul_lt_iff₀ (by positivity)]
    exact hfε


  · have hx' : charge knot r x = 0 := by
      rw [charge, infDist_zero_of_mem hx]; ring
    refine ⟨fun _ => x, analyticOnNhd_const, rfl, fun _ _ _ => min_le_right _ _, ?_, ?_⟩
    · rw [circleAverage_const, sub_self, norm_zero, sq, mul_zero]; positivity
    · rwa [circleAverage_const, hx']

end OAI.NumberTheory.Transcendence.Schanuel.DiskExit

end
end
end

-- OAI.NumberTheory.Transcendence.Entropic.P.Defs
section

/-!
# Finite Shannon entropy

For `Entropic`, extending `Law` (expectation, product, iid etc., on Mathlib's
simplex) with an entropy calculus for joint laws of finite-valued observations of a
finite-support random variable. Same basic entropy as the released Matrix proofs
(`ComplexFiniteEntropy` etc.), including chain rule as there; we give the arguments
here as we need entropy on arbitrary alphabets (bins, real-valued observations,
varying labels that live in large spaces) rather than finite types.

* Law symbol: `μ.avg f`, `μ.prob (fun x => ...)`, `μ.map X`.
* Nat-log entropies: `μ.ent`, `μ.H X`, `μ.CE X Y` (X given Y), `μ.MI X Y`,
  `μ.CMI X Y Z` (X and Y given Z).
* Joint observation symbol `Law.pair X Y` (pairs), right associative.
* `μ.Reads X Y`: Y determined by X on support.
* `μ.cond X a`: law given X=a; defaults to μ if probability zero.
* Structural lemmas include `CE_eq_avg`, `CE_mono`, `CE_anti`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Interpolation

open Finset

variable {Ω A B C D : Type*} (μ : Law Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C)

/-- Pair of observations. -/
def Law.pair : Ω → A × B :=
  fun ω => (X ω, Y ω)



namespace Law

@[simp] theorem pair_apply (ω : Ω) : (Law.pair X Y) ω = (X ω, Y ω) := rfl

/-- On support, X determines Y. -/
def Reads : Prop :=
  ∀ ⦃s⦄, s ∈ μ.supp → ∀ ⦃t⦄, t ∈ μ.supp → X s = X t → Y s = Y t

open Classical in
/-- Conditional law given X=a, or μ if zero probability. -/
def cond (a : A) : Law Ω :=
  if h : 0 < μ.prob (fun s => X s = a) then μ.given _ h else μ

/-- Shannon entropy. -/
def ent : ℝ := μ.avg fun s => -Real.log (μ.weight s)

/-- Relative entropy (intended only when `μ.supp ⊆ ν.supp`). -/
def KL (ν : Law Ω) : ℝ :=
  μ.avg (fun s => -Real.log (ν.weight s)) - μ.ent

/-- Entropy of an observation. -/
def H : ℝ := (μ.map X).ent

/-- Conditional entropy of X given Y. -/
def CE : ℝ := μ.H (Law.pair X Y) - μ.H Y

/-- Mutual information. -/
def MI : ℝ := μ.H X + μ.H Y - μ.H (Law.pair X Y)

/-- Conditional mutual information of X and Y given Z. -/
def CMI : ℝ := μ.CE X Z - μ.CE X (Law.pair Y Z)

/-! ## Determination -/

section Reads

variable {μ X Y Z}

theorem Reads.refl : μ.Reads X X := fun _ _ _ _ => id

theorem Reads.trans (h : μ.Reads X Y) (k : μ.Reads Y Z) : μ.Reads X Z :=
  fun _ hs _ ht e => k hs ht (h hs ht e)

theorem Reads.fst : μ.Reads (Law.pair X Y) X :=
  fun _ _ _ _ e => congrArg Prod.fst e

theorem Reads.snd : μ.Reads (Law.pair X Y) Y :=
  fun _ _ _ _ e => congrArg Prod.snd e

theorem Reads.pair (h : μ.Reads X Y) (k : μ.Reads X Z) : μ.Reads X (Law.pair Y Z) :=
  fun _ hs _ ht e => Prod.ext (h hs ht e) (k hs ht e)

theorem Reads.swap : μ.Reads (Law.pair X Y) (Law.pair Y X) :=
  .pair .snd .fst

theorem Reads.id : μ.Reads id X :=
  fun _ _ _ _ e => congrArg X e

theorem Reads.const {a : A} : μ.Reads Y (fun _ => a) :=
  fun _ _ _ _ _ => rfl

theorem Reads.of_factors (f : A → B) (h : ∀ s ∈ μ.supp, Y s = f (X s)) :
    μ.Reads X Y := by
  intro s hs t ht e
  rw [h s hs, h t ht, e]

theorem Reads.factors (h : μ.Reads X Y) : ∃ f : A → B, ∀ s ∈ μ.supp, Y s = f (X s) := by
  have h₀ (a : A) : ∃ b, ∀ s ∈ μ.supp, X s = a → Y s = b := by
    by_cases e : ∃ s ∈ μ.supp, X s = a
    · obtain ⟨t, ht, rfl⟩ := e
      exact ⟨Y t, fun _ hs => h hs ht⟩
    · obtain ⟨t,_⟩ := μ.nonempty
      exact ⟨Y t, fun s hs he => (e ⟨s,hs,he⟩).elim⟩
  choose f hf using h₀
  exact ⟨f, fun s hs => hf _ s hs rfl⟩

end Reads

/-! ## Conditioning -/

theorem mem_map {s : Ω} (hs : s ∈ μ.supp) : X s ∈ (μ.map X).supp :=
  mem_supp_map.mpr ⟨s, hs, rfl⟩

theorem map_pos {s : Ω} (hs : s ∈ μ.supp) : 0 < (μ.map X).weight (X s) :=
  mem_supp_pos.mp (μ.mem_map X hs)

section Cond

variable {μ X} {a : A} {s : Ω}

theorem cond_pos (ha : a ∈ (μ.map X).supp) : 0 < μ.prob (fun s => X s = a) := by
  rw [← weight_map]
  exact mem_supp_pos.mp ha

theorem cond_eq_given (ha : a ∈ (μ.map X).supp) :
    μ.cond X a = μ.given (fun s => X s = a) (cond_pos ha) :=
  dite_eq_left _

theorem mem_supp_cond (ha : a ∈ (μ.map X).supp) :
    s ∈ (μ.cond X a).supp ↔ s ∈ μ.supp ∧ X s = a := by
  rw [cond_eq_given ha, mem_supp_given]

theorem mem_cond (μ : Law Ω) (X : Ω → A) (hs : s ∈ μ.supp) :
    s ∈ (μ.cond X (X s)).supp :=
  (mem_supp_cond (μ.mem_map X hs)).mpr ⟨hs, rfl⟩

theorem supp_cond_subset (μ : Law Ω) (X : Ω → A) (a : A) :
    (μ.cond X a).supp ⊆ μ.supp := by
  unfold cond
  split
  · exact fun _ hs => ((mem_supp_given ..).mp hs).1
  · exact Finset.Subset.refl _

theorem weight_zero (hs : s ∉ μ.supp) : μ.weight s = 0 :=
  not_not.mp (mt mem_supp.mpr hs)

end Cond

theorem mul_weight_cond [DecidableEq A] (a : A) (s : Ω) :
    (μ.map X).weight a * (μ.cond X a).weight s = if X s = a then μ.weight s else 0 := by
  by_cases ha : a ∈ (μ.map X).supp
  · rw [cond_eq_given ha, weight_given, weight_map, mul_div_cancel₀ _ (cond_pos ha).ne']
  · rw [weight_zero ha, zero_mul]
    split
    · rename_i h; subst a
      exact (weight_zero (mt (mem_map μ X) ha)).symm
    · rfl

theorem bind_cond : (μ.map X).bind (μ.cond X) = μ := by
  classical
  apply Law.ext; rintro s
  simp only [weight_bind, avg, smul_eq_mul, mul_weight_cond, sum_ite_eq]
  split
  · rfl
  · rename_i h
    exact (weight_zero (mt (mem_map μ X) h)).symm

theorem disintegrate {M : Type*} [AddCommMonoid M] [Module ℝ M] (f : A → Ω → M) :
    (μ.map X).avg (fun a => (μ.cond X a).avg (f a)) = μ.avg (fun s => f (X s) s) := by
  conv => rhs; rw [← bind_cond μ X, avg_bind]
  exact avg_congr fun a ha => avg_congr fun s hs => by rw [((mem_supp_cond ha).mp hs).2]

theorem weight_pair (a : A) (b : B) :
    (μ.map (Law.pair X Y)).weight (a,b) =
    (μ.map Y).weight b * ((μ.cond Y b).map X).weight a := by
  classical
  rw [weight_map, prob_eq]
  refine (disintegrate μ Y (fun c s => if (X s,c) = (a,b) then (1 : ℝ) else 0)).symm.trans ?_
  rw [← smul_eq_mul, ← avg_ite_eq _ b (fun c => ((μ.cond Y c).map X).weight a)]
  refine avg_congr fun c _ => ?_
  split
  · rename_i h; subst c
    rw [weight_map, prob_eq]
    simp
  · rename_i h
    simp [h]

/-! ## Unconditional entropy -/

theorem weight_le_one (s : Ω) : μ.weight s ≤ 1 := by
  rw [← prob_eq_weight]
  exact prob_le_one ..

theorem ent_nonneg : 0 ≤ μ.ent :=
  μ.avg_nonneg fun s _ => neg_nonneg.mpr (Real.log_nonpos (μ.nonneg s) (μ.weight_le_one s))

theorem H_nonneg : 0 ≤ μ.H X := (μ.map X).ent_nonneg

/-- Coding bound (Gibbs inequality). `q` only need be a sub-probability on the support. -/
theorem gibbs (q : Ω → ℝ) (pos : ∀ s ∈ μ.supp, 0 < q s)
    (hsum : ∑ s ∈ μ.supp, q s ≤ 1) :
    μ.ent ≤ μ.avg (fun s => -Real.log (q s)) := by
  rw [← sub_nonpos, ent, ← avg_sub]
  calc
    _ ≤ ∑ s ∈ μ.supp, (q s - μ.weight s) := by
      apply sum_le_sum
      intro s hs
      dsimp only
      rw [smul_eq_mul, neg_sub_neg, ← Real.log_div (pos s hs).ne' (mem_supp.mp hs)]
      have hp := mem_supp_pos.mp hs
      refine (mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos (pos s hs) hp)) hp.le).trans_eq ?_
      rw [mul_sub, mul_div_cancel₀ _ hp.ne', mul_one]
    _ ≤ 0 := by rwa [sum_sub_distrib, μ.total, sub_nonpos]

theorem cross_entropy (ν : Law Ω) (h : μ.supp ⊆ ν.supp) :
    μ.ent ≤ μ.avg (fun s => -Real.log (ν.weight s)) :=
  μ.gibbs _ (fun _ hs => mem_supp_pos.mp (h hs)) <|
    (sum_le_sum_of_subset_of_nonneg h (fun s _ _ => ν.nonneg s)).trans_eq ν.total

theorem KL_nonneg {μ ν : Law Ω} (h : μ.supp ⊆ ν.supp) :
    0 ≤ μ.KL ν :=
  sub_nonneg.mpr (μ.cross_entropy ν h)

theorem H_eq_avg : μ.H X = μ.avg (fun s => -Real.log ((μ.map X).weight (X s))) :=
  avg_map ..

theorem H_cross_entropy (ν : Law A) (h : ∀ s ∈ μ.supp, X s ∈ ν.supp) :
    μ.H X ≤ μ.avg (fun s => -Real.log (ν.weight (X s))) := by
  refine ((μ.map X).cross_entropy ν ?_).trans_eq (avg_map ..)
  intro a ha
  obtain ⟨s,hs,rfl⟩ := mem_supp_map.mp ha
  exact h s hs

theorem H_id : μ.H id = μ.ent := congrArg ent μ.map_id

theorem H_map (Y : A → B) :
    (μ.map X).H Y = μ.H (Y ∘ X) := by rw [H, H, map_map]; rfl

theorem ent_le_log_card : μ.ent ≤ Real.log #μ.supp := by
  classical
  refine (μ.cross_entropy (uniformOn μ.supp μ.nonempty) (by simp)).trans (μ.avg_le ?_)
  intro s hs
  rw [weight_uniformOn, ite_eq_left hs, Real.log_inv, neg_neg]

theorem ent_le_of_card {r : ℝ} (h : (#μ.supp : ℝ) ≤ Real.exp r) :
    μ.ent ≤ r :=
  μ.ent_le_log_card.trans ((Real.log_le_iff_le_exp
    (by exact_mod_cast card_pos.mpr μ.nonempty)).mpr h)

theorem H_le_log_card : μ.H X ≤ Real.log #(μ.map X).supp := (μ.map X).ent_le_log_card

theorem H_le_of_card {r : ℝ} (h : (#(μ.map X).supp : ℝ) ≤ Real.exp r) :
    μ.H X ≤ r := (μ.map X).ent_le_of_card h

theorem supp_map_subset {t : Finset A} (h : ∀ s ∈ μ.supp, X s ∈ t) : (μ.map X).supp ⊆ t := by
  intro a ha
  obtain ⟨s,hs,rfl⟩ := mem_supp_map.mp ha
  exact h s hs

theorem H_le_log_card_of_mem (t : Finset A) (h : ∀ s ∈ μ.supp, X s ∈ t) :
    μ.H X ≤ Real.log #t :=
  (μ.H_le_log_card X).trans <| Real.log_le_log
    (by exact_mod_cast card_pos.mpr (μ.map X).nonempty)
    (by exact_mod_cast card_le_card (μ.supp_map_subset X h))

theorem H_le_of_mem {r : ℝ} (t : Finset A) (ht : (#t : ℝ) ≤ Real.exp r)
    (h : ∀ s ∈ μ.supp, X s ∈ t) : μ.H X ≤ r :=
  μ.H_le_of_card X ((Nat.cast_le.mpr (card_le_card (μ.supp_map_subset X h))).trans ht)

theorem H_le_log_fintype [Fintype A] : μ.H X ≤ Real.log (Fintype.card A) :=
  μ.H_le_log_card_of_mem X univ (fun _ _ => mem_univ _)

theorem H_const (a : A) : μ.H (fun _ => a) = 0 := by
  refine le_antisymm (μ.H_le_of_mem _ {a} (by simp) (fun _ _ => mem_singleton_self _)) (μ.H_nonneg _)

theorem ent_uniformOn (t : Finset A) (ht : t.Nonempty) :
    (uniformOn t ht).ent = Real.log #t := by
  classical
  refine (avg_congr ?_).trans ((uniformOn t ht).avg_const _)
  intro a ha
  rw [supp_uniformOn] at ha
  rw [weight_uniformOn, ite_eq_left ha, Real.log_inv, neg_neg]

theorem ent_uniform [Fintype A] [Nonempty A] : (uniform A).ent = Real.log (Fintype.card A) :=
  ent_uniformOn ..

section
variable {μ X Y}

theorem H_mono (h : μ.Reads Y X) : μ.H X ≤ μ.H Y := by
  rw [H_eq_avg, H_eq_avg]
  refine μ.avg_mono fun s hs => neg_le_neg (Real.log_le_log (μ.map_pos Y hs) ?_)
  rw [weight_map, weight_map]
  exact μ.prob_mono fun t ht => h ht hs

theorem H_eq (h : μ.Reads Y X) (k : μ.Reads X Y) :
    μ.H X = μ.H Y :=
  le_antisymm (H_mono h) (H_mono k)

theorem H_congr {W : Ω → A} (h : ∀ s ∈ μ.supp, X s = W s) :
    μ.H X = μ.H W :=
  congrArg ent (map_congr h)

end

theorem H_pair_comm : μ.H (Law.pair X Y) = μ.H (Law.pair Y X) :=
  H_eq .swap .swap

theorem H_pair_assoc : μ.H (Law.pair (Law.pair X Y) Z) = μ.H (Law.pair X (Law.pair Y Z)) :=
  H_eq
    (.pair (.pair .fst (.trans .snd .fst)) (.trans .snd .snd))
    (.pair (.trans .fst .fst) (.pair (.trans .fst .snd) .snd))

theorem H_le_ent : μ.H X ≤ μ.ent :=
  (H_mono .id).trans_eq μ.H_id

/-! ## Conditional entropy -/

theorem CE_eq_avg_log : μ.CE X Y = μ.avg
    (fun s => -Real.log (((μ.cond Y (Y s)).map X).weight (X s))) := by
  rw [CE, H_eq_avg, H_eq_avg, ← avg_sub]
  refine avg_congr fun s hs => ?_
  rw [pair_apply, weight_pair,
    Real.log_mul (μ.map_pos Y hs).ne' (map_pos _ X (μ.mem_cond Y hs)).ne']
  ring

theorem CE_eq_avg : μ.CE X Y = (μ.map Y).avg (fun b => (μ.cond Y b).H X) := by
  simp only [CE_eq_avg_log, H_eq_avg]
  exact (μ.disintegrate Y
    (fun b s => -Real.log (((μ.cond Y b).map X).weight (X s)))).symm

theorem CE_eq_avg' : μ.CE X Y = μ.avg (fun s => (μ.cond Y (Y s)).H X) := by
  rw [CE_eq_avg, avg_map]

theorem CE_nonneg : 0 ≤ μ.CE X Y :=
  sub_nonneg.mpr (H_mono .snd)

theorem CE_cross_entropy (ν : B → Law A) (h : ∀ s ∈ μ.supp, X s ∈ (ν (Y s)).supp) :
    μ.CE X Y ≤ μ.avg (fun s => -Real.log ((ν (Y s)).weight (X s))) := by
  rw [CE_eq_avg, ← μ.disintegrate Y (fun b s => -Real.log ((ν b).weight (X s)))]
  refine avg_mono _ fun b hb => H_cross_entropy _ X (ν b) (fun s hs => ?_)
  obtain ⟨h₀,rfl⟩ := (mem_supp_cond hb).mp hs
  exact h s h₀

theorem CE_le_H : μ.CE X Y ≤ μ.H X := by
  rw [H_eq_avg]
  exact μ.CE_cross_entropy X Y (fun _ => μ.map X) (fun _ hs => μ.mem_map X hs)

section
variable {μ X Y Z}

/-- Conditioning on more can only lower the conditional entropy. -/
theorem CE_anti (h : μ.Reads Y Z) : μ.CE X Y ≤ μ.CE X Z := by
  obtain ⟨f,hf⟩ := h.factors
  refine (μ.CE_cross_entropy X Y (fun b => (μ.cond Z (f b)).map X) ?_).trans_eq ?_
  · intro s hs
    rw [← hf s hs]
    exact mem_map _ X (μ.mem_cond Z hs)
  · rw [CE_eq_avg_log]
    exact avg_congr fun s hs => by rw [hf s hs]

theorem CE_mono' (h : μ.Reads (Law.pair Y Z) X) : μ.CE X Z ≤ μ.CE Y Z :=
  sub_le_sub (H_mono (.pair h .snd)) le_rfl

theorem CE_mono (h : μ.Reads Y X) : μ.CE X Z ≤ μ.CE Y Z :=
  CE_mono' (.trans .fst h)

theorem Reads.CE_eq_zero (h : μ.Reads Y X) : μ.CE X Y = 0 :=
  sub_eq_zero.mpr (H_eq (.pair h .refl) .snd)

end

theorem CE_const_right (b : B) : μ.CE X (fun _ => b) = μ.H X := by
  rw [CE, H_const, sub_zero]
  exact H_eq (.pair .refl .const) .fst

theorem CE_map (Y : A → B) (Z : A → C) :
    (μ.map X).CE Y Z = μ.CE (Y ∘ X) (Z ∘ X) := by
  rw [CE, CE, H_map, H_map]
  rfl

theorem H_pair : μ.H (Law.pair X Y) = μ.CE X Y + μ.H Y :=
  (sub_add_cancel _ _).symm

theorem CE_pair : μ.CE (Law.pair X Y) Z = μ.CE X (Law.pair Y Z) + μ.CE Y Z := by
  rw [CE, CE, CE, H_pair_assoc, sub_add_sub_cancel]

theorem CE_pair_comm : μ.CE (Law.pair X Y) Z = μ.CE (Law.pair Y X) Z :=
  le_antisymm (CE_mono .swap) (CE_mono .swap)

theorem H_pair_le : μ.H (Law.pair X Y) ≤ μ.H X + μ.H Y := by
  rw [H_pair]
  gcongr
  exact CE_le_H ..

theorem CE_pair_le : μ.CE (Law.pair X Y) Z ≤ μ.CE X Z + μ.CE Y Z := by
  rw [CE_pair]
  exact add_le_add (CE_anti .snd) le_rfl

theorem H_le_CE_add : μ.H X ≤ μ.CE X Y + μ.H Y :=
  (H_mono .fst).trans_eq (μ.H_pair X Y)

theorem CE_triangle : μ.CE X Z ≤ μ.CE X Y + μ.CE Y Z := by
  calc
    _ ≤ μ.CE (Law.pair X Y) Z := CE_mono .fst
    _ = _ := μ.CE_pair X Y Z
    _ ≤ _ := add_le_add (CE_anti .fst) le_rfl

theorem CE_eq_avg_CE :
    μ.CE X (Law.pair Y Z) = (μ.map Z).avg (fun c => (μ.cond Z c).CE X Y) := by
  conv => rhs; unfold CE
  rw [avg_sub, ← CE_eq_avg, ← CE_eq_avg, CE_pair, add_sub_cancel_right]

theorem CE_le_of_card {r : ℝ}
    (h : ∀ b ∈ (μ.map Y).supp, (#((μ.cond Y b).map X).supp : ℝ) ≤ Real.exp r) :
    μ.CE X Y ≤ r := by
  rw [CE_eq_avg]
  exact avg_le _ fun b hb => H_le_of_card _ _ (h b hb)

/-- If for each s, given its Y-value, there are at most exp(r(s)) possible X-values,
conditional entropy is bounded by the expectation of r. -/
theorem CE_le_avg (r : Ω → ℝ)
    (h : ∀ s ∈ μ.supp, ∃ t : Finset A, (#t : ℝ) ≤ Real.exp (r s) ∧
      ∀ u ∈ μ.supp, Y u = Y s → X u ∈ t) :
    μ.CE X Y ≤ μ.avg r := by
  rw [CE_eq_avg']
  refine avg_mono _ fun s hs => ?_
  obtain ⟨t,ht,e⟩ := h s hs
  refine H_le_of_mem _ _ t ht (fun u hu => ?_)
  obtain ⟨hu',eq⟩ := (mem_supp_cond (μ.mem_map Y hs)).mp hu
  exact e _ hu' eq

theorem CE_le_of_mem {r : ℝ}
    (h : ∀ s ∈ μ.supp, ∃ t : Finset A, (#t : ℝ) ≤ Real.exp r ∧
      ∀ u ∈ μ.supp, Y u = Y s → X u ∈ t) :
    μ.CE X Y ≤ r :=
  (μ.CE_le_avg X Y (fun _ => r) h).trans_eq (μ.avg_const _)

/-! ## Mutual information -/

theorem MI_comm : μ.MI X Y = μ.MI Y X := by
  rw [MI, MI, H_pair_comm, add_comm]

theorem MI_eq : μ.MI X Y = μ.H X - μ.CE X Y := by
  rw [MI, CE]
  ring

theorem MI_nonneg : 0 ≤ μ.MI X Y :=
  sub_nonneg.mpr (μ.H_pair_le X Y)

theorem MI_le_H : μ.MI X Y ≤ μ.H X := by
  rw [MI_eq]
  exact sub_le_self _ (μ.CE_nonneg X Y)

theorem MI_map (Y : A → B) (Z : A → C) :
    (μ.map X).MI Y Z = μ.MI (Y ∘ X) (Z ∘ X) := by
  rw [MI_eq, MI_eq, H_map, CE_map]

theorem CMI_nonneg : 0 ≤ μ.CMI X Y Z :=
  sub_nonneg.mpr (CE_anti .snd)

theorem CMI_eq : μ.CMI X Y Z = μ.CE X Z + μ.CE Y Z - μ.CE (Law.pair X Y) Z := by
  rw [CMI, CE_pair]
  ring

theorem CMI_comm : μ.CMI X Y Z = μ.CMI Y X Z := by
  rw [CMI_eq, CMI_eq, add_comm, CE_pair_comm]

theorem CMI_le_CE : μ.CMI X Y Z ≤ μ.CE X Z :=
  sub_le_self _ (μ.CE_nonneg X _)

theorem MI_pair_right : μ.MI X (Law.pair Y Z) = μ.CMI X Y Z + μ.MI X Z := by
  rw [CMI, MI_eq, MI_eq]
  ring

theorem MI_pair_left : μ.MI (Law.pair X Y) Z = μ.CMI X Z Y + μ.MI Y Z := by
  rw [MI_comm, MI_pair_right, CMI_comm, MI_comm]

theorem CMI_eq_avg :
    μ.CMI X Y Z = (μ.map Z).avg (fun c => (μ.cond Z c).MI X Y) := by
  simp only [CMI_eq, CE_eq_avg, MI, avg_sub, avg_add]

section
variable {μ X Y Z}

theorem MI_mono_right (h : μ.Reads Z Y) :
    μ.MI X Y ≤ μ.MI X Z := by
  rw [MI_eq, MI_eq]
  exact sub_le_sub le_rfl (CE_anti h)

theorem MI_mono_left (h : μ.Reads Y X) :
    μ.MI X Z ≤ μ.MI Y Z := by
  rw [MI_comm, μ.MI_comm Y Z]
  exact MI_mono_right h

theorem MI_mono {W : Ω → D} (h : μ.Reads Z X) (k : μ.Reads W Y) :
    μ.MI X Y ≤ μ.MI Z W :=
  (MI_mono_left h).trans (MI_mono_right k)

end

theorem MI_change_one :
    μ.MI X Z ≤ μ.MI Y Z + μ.CE X Y := by
  rw [add_comm]
  exact (MI_mono_left .fst).trans ((μ.MI_pair_left X Y Z).trans_le
    (add_le_add (CMI_le_CE ..) le_rfl))

theorem MI_change (W : Ω → D) :
    μ.MI X Y ≤ μ.MI Z W + μ.CE X Z + μ.CE Y W := by
  rw [MI_comm]
  refine (μ.MI_change_one Y W X).trans (add_le_add ?_ le_rfl)
  rw [MI_comm]
  exact μ.MI_change_one X Z W

/-! ## Extending by kernels -/

section Extend
variable (p : Ω → Law A)

/-- Joint law of a sample and a downstream draw. Marginalizing out the sample gives `bind`. -/
def addVar : Law (Ω × A) :=
  μ.bind fun s => (p s).map (Prod.mk s)

theorem avg_addVar {M : Type*} [AddCommMonoid M] [Module ℝ M] (f : Ω × A → M) :
    (μ.addVar p).avg f = μ.avg (fun s => (p s).avg (fun a => f (s,a))) := by
  simp [addVar]

theorem map_fst_addVar : (μ.addVar p).map Prod.fst = μ :=
  ext_avg fun _ => by simp [avg_addVar]

theorem map_snd_addVar : (μ.addVar p).map Prod.snd = μ.bind p :=
  ext_avg fun _ => by simp [avg_addVar]

theorem weight_addVar (z : Ω × A) :
    (μ.addVar p).weight z = μ.weight z.1 * (p z.1).weight z.2 := by
  classical
  rcases z with ⟨s,a⟩
  rw [weight_eq, avg_addVar, ← smul_eq_mul, ← avg_ite_eq μ s (fun t => (p t).weight a)]
  refine avg_congr fun t _ => ?_
  by_cases h : t = s
  · rw [h]
    simp [weight_eq]
  · simp [h]

theorem mem_supp_addVar {z : Ω × A} :
    z ∈ (μ.addVar p).supp ↔ z.1 ∈ μ.supp ∧ z.2 ∈ (p z.1).supp := by
  simp [mem_supp, weight_addVar]

theorem cond_addVar {s : Ω} (hs : s ∈ μ.supp) :
    (μ.addVar p).cond Prod.fst s = (p s).map (Prod.mk s) := by
  classical
  apply Law.ext; rintro ⟨t,a⟩
  apply mul_left_cancel₀ (mem_supp.mp hs)
  have e := mul_weight_cond (μ.addVar p) Prod.fst s (t,a)
  rw [map_fst_addVar, weight_addVar] at e
  rw [e, weight_map]
  by_cases h : t = s
  · simp [h]
  · simp [h, Ne.symm h, prob]

theorem CE_addVar (F : Ω × A → B) :
    (μ.addVar p).CE F Prod.fst = μ.avg (fun s => (p s).H (fun a => F (s,a))) := by
  rw [CE_eq_avg, map_fst_addVar]
  exact avg_congr fun s hs => by rw [cond_addVar μ p hs, H_map]; rfl

theorem ent_addVar :
    (μ.addVar p).ent = μ.ent + μ.avg (fun s => (p s).ent) := by
  let v := μ.addVar p
  change v.ent = _
  rw [← v.H_id, show id = Law.pair Prod.fst Prod.snd from rfl, H_pair_comm, H_pair]
  unfold v
  rw [CE_addVar, H, map_fst_addVar, add_comm]
  exact congrArg (_ + ·) (avg_congr fun _ _ => H_id _)

theorem ent_prod (ν : Law A) :
    (μ.prod ν).ent = μ.ent + ν.ent := by
  change (μ.addVar (fun _ => ν)).ent = _
  rw [ent_addVar, avg_const]

theorem MI_eq_zero_of_prod (h : μ.map (Law.pair X Y) = (μ.map X).prod (μ.map Y)) :
    μ.MI X Y = 0 := by
  simp only [MI, H, h, ent_prod, sub_self]

variable (f : A → B) (g : A → C)

private theorem CE_bind_sub :
    (μ.bind p).CE f g - μ.avg (fun s => (p s).CE f g) =
      (μ.addVar p).CMI Prod.fst (f ∘ Prod.snd) (g ∘ Prod.snd) := by
  rw [CMI_comm, CMI, ← map_snd_addVar, CE_map]
  congr 1
  have es : (μ.addVar p).CE (f ∘ Prod.snd) (Law.pair Prod.fst (g ∘ Prod.snd)) =
      (μ.addVar p).CE (f ∘ Prod.snd) (Law.pair (g ∘ Prod.snd) Prod.fst) :=
    le_antisymm (CE_anti .swap) (CE_anti .swap)
  rw [es, CE_eq_avg_CE, map_fst_addVar]
  exact avg_congr fun s hs => by rw [cond_addVar μ p hs, CE_map]; rfl

theorem le_CE_bind : μ.avg (fun s => (p s).CE f g) ≤ (μ.bind p).CE f g := by
  rw [← sub_nonneg, CE_bind_sub]
  exact CMI_nonneg ..

theorem CE_bind_le : (μ.bind p).CE f g ≤ μ.avg (fun s => (p s).CE f g) + μ.ent := by
  rw [add_comm, ← sub_le_iff_le_add, CE_bind_sub]
  exact ((CMI_le_CE ..).trans (CE_le_H ..)).trans_eq (by rw [H, map_fst_addVar])

end Extend

/-- If the downstream kernel depends only on X, the downstream variable is conditionally
independent of the old sample given X. -/
theorem CMI_addVar (p : A → Law B) :
    (μ.addVar (p ∘ X)).CMI Prod.snd Prod.fst (X ∘ Prod.fst) = 0 := by
  let v := μ.addVar (p ∘ X)
  change v.CMI _ _ _ = _
  refine le_antisymm ?_ (CMI_nonneg ..)
  rw [CMI, sub_nonpos]
  calc
    _ ≤ v.avg (fun s => -Real.log ((p (X s.1)).weight s.2)) :=
      v.CE_cross_entropy _ _ p (fun z hz => ((mem_supp_addVar ..).mp hz).2)
    _ = v.CE Prod.snd Prod.fst := by
      unfold v
      rw [avg_addVar, CE_addVar]
      exact avg_congr fun _ _ => (H_id _).symm
    _ ≤ _ := CE_anti (.pair .refl (.of_factors X (fun _ _ => rfl)))

/-! ## Products -/

theorem map_fst_prod (ν : Law A) : (μ.prod ν).map Prod.fst = μ :=
  μ.map_fst_addVar _

theorem map_snd_prod (ν : Law A) : (μ.prod ν).map Prod.snd = ν :=
  ext_avg fun _ => by simp [avg_prod]

theorem MI_prod (ν : Law A) : (μ.prod ν).MI Prod.fst Prod.snd = 0 :=
  MI_eq_zero_of_prod _ _ _ (by rw [map_fst_prod, map_snd_prod]; exact map_id _)

variable {ι : Type*} [Fintype ι] {T : ι → Type*}

private theorem cross_pi (v : Law (∀ i, T i)) (p : ∀ i, Law (T i))
    (h : ∀ i, v.map (fun x => x i) = p i) :
    v.avg (fun x => -Real.log ((pi p).weight x)) = ∑ i, (p i).ent := by
  calc
    _ = v.avg (fun x => ∑ i, -Real.log ((p i).weight (x i))) := by
      refine avg_congr fun x hx => ?_
      rw [weight_pi, Real.log_prod, sum_neg_distrib]
      exact fun i _ => by rw [← h i]; exact mem_supp.mp (mem_map _ _ hx)
    _ = _ := by
      rw [avg_sum]
      exact sum_congr rfl fun i _ => by rw [← h i, ent, avg_map]

theorem ent_pi (p : ∀ i, Law (T i)) : (pi p).ent = ∑ i, (p i).ent :=
  cross_pi _ p (pi_proj p)

theorem ent_iid (n : ℕ) : (μ.iid n).ent = n * μ.ent := by
  simp [iid, ent_pi]

theorem H_pi_le (F : Ω → ∀ i, T i) :
    μ.H F ≤ ∑ i, μ.H (fun s => F s i) := by
  let p i := μ.map (fun s => F s i)
  refine (cross_entropy (μ.map F) (pi p) ?_).trans_eq (cross_pi _ p (fun _ => map_map ..))
  intro x hx
  obtain ⟨s,hs,rfl⟩ := mem_supp_map.mp hx
  exact mem_supp_pi.mpr fun _ => mem_map _ _ hs

theorem CE_pi_le (F : Ω → ∀ i, T i) :
    μ.CE F X ≤ ∑ i, μ.CE (fun s => F s i) X := by
  simp only [CE_eq_avg]
  rw [← avg_sum]
  exact avg_mono _ (fun _ _ => H_pi_le ..)

theorem H_iid_reindex {n m : ℕ} {f : Fin m → Fin n} (hf : Function.Injective f) :
    (μ.iid n).H (fun s i => s (f i)) = m * μ.ent := by
  rw [H, iid, pi_reindex _ hf]
  exact ent_iid ..

end Law
end OAI.NumberTheory.Transcendence.MixedTate.Interpolation

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Entropy
section

/-!
# Entropy API for wire statistics

For finite alphabets we use uniform labels; statistics valued in any `Type`.
Definition by the existing Shannon entropy (`Law.H`). Natural log throughout.
Simple inequalities here are wrappers around that library; for more, unfold
`shannon` and use `Law` directly (including its joint-law symbol `⊔ᵣ`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation

variable {X Y Z A C : Type}

/-- Partition refinement. -/
def Refines (f : X → Y) (g : X → Z) : Prop :=
  ∀ ⦃x x'⦄, f x = f x' → g x = g x'

namespace Refines

lemma refl (f : X → Y) : Refines f f :=
  fun _ _ e => e

lemma trans {f : X → Y} {g : X → Z} {h : X → A} (hf : Refines f g) (hg : Refines g h) :
    Refines f h :=
  fun _ _ e => hg (hf e)

lemma of_injective {f : X → Y} {g : X → Z} (h : Function.Injective f) :
    Refines f g :=
  fun _ _ e => congrArg g (h e)

lemma id {g : X → Z} : Refines id g :=
  of_injective Function.injective_id

lemma comp {f : X → Y} {g : X → Z} (h : Refines f g) (a : A → X) :
    Refines (f ∘ a) (g ∘ a) :=
  fun _ _ e => h e

lemma fst {f : X → Y} {g : X → Z} : Refines (fun x => (f x, g x)) f :=
  fun _ _ e => congrArg Prod.fst e

lemma snd {f : X → Y} {g : X → Z} : Refines (fun x => (f x, g x)) g :=
  fun _ _ e => congrArg Prod.snd e

lemma pair {f : X → A} {g : X → Y} {h : X → Z} (hg : Refines f g) (hh : Refines f h) :
    Refines f (fun x => (g x, h x)) :=
  fun _ _ e => Prod.ext (hg e) (hh e)

lemma const {f : X → A} {y : Y} : Refines f (fun _ => y) :=
  fun _ _ _ => rfl

lemma of_comp {f : X → A} {g : A → Y} : Refines f (g ∘ f) :=
  fun _ _ e => congrArg g e

lemma reads {f : X → Y} {g : X → Z} {μ : Law X} (h : Refines f g) : μ.Reads f g :=
  fun _ _ _ _ e => h e

end Refines

/-! ## Uniform law -/

open scoped Alphabet

def unif (X : Type) [Alphabet X] : Law X :=
  letI := Fintype.ofFinite X
  Law.uniform X

variable [Alphabet X]

lemma unif_eq (X : Type) [Alphabet X] [i : Fintype X] :
    unif X = Law.uniform X := by
  have hi : i = @Fintype.ofFinite X (Alphabet.finite) := Subsingleton.elim _ _
  subst i
  rfl

@[simp]
lemma weight_unif (x : X) : (unif X).weight x = (Nat.card X : ℝ)⁻¹ := by
  let := Fintype.ofFinite X
  rw [unif_eq, Law.weight_uniform, Nat.card_eq_fintype_card]

@[simp] lemma mem_supp_unif (x : X) : x ∈ (unif X).supp := by
  let := Fintype.ofFinite X
  simp [unif_eq]

lemma prob_unif (p : X → Prop) :
    (unif X).prob p = (Nat.card {x // p x} : ℝ) / Nat.card X := by
  classical
  let := Fintype.ofFinite X
  rw [unif_eq, Law.uniform, Law.prob_uniformOn]
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma weight_map_unif (f : X → Y) (y : Y) :
    ((unif X).map f).weight y =
      (Nat.card {x // f x = y} : ℝ) / Nat.card X := by
  rw [Law.weight_map, prob_unif]

lemma Refines.factors {f : X → Y} {g : X → Z} (h : Refines f g) :
    ∃ a, g = a ∘ f := by
  obtain ⟨a,h⟩ := (h.reads (μ := unif X)).factors
  exact ⟨a, funext (fun x => h x (mem_supp_unif _))⟩

lemma map_unif [Alphabet Y] (e : X ≃ Y) :
    (unif X).map e = unif Y := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [unif_eq, unif_eq, Law.uniform_map]

lemma unif_prod (X Y : Type) [Alphabet X] [Alphabet Y] :
    unif (X × Y) = (unif X).prod (unif Y) :=
  Law.ext fun x => by
    rw [Law.weight_prod, weight_unif, weight_unif, weight_unif, Nat.card_prod, Nat.cast_mul,
      mul_inv]

@[simp] lemma ent_unif (X : Type) [Alphabet X] :
    (unif X).ent = width X := by
  let := Fintype.ofFinite X
  rw [unif_eq, Law.ent_uniform, width, Nat.card_eq_fintype_card]

/-! ## Shannon entropy -/

/-- Shannon entropy of a wire statistic (natural log). -/
def shannon (f : X → Y) : ℝ :=
  (unif X).H f

lemma shannon_nonneg (f : X → Y) : 0 ≤ shannon f :=
  Law.H_nonneg _ _

lemma shannon_mono {f : X → Y} {g : X → Z} (h : Refines f g) :
    shannon g ≤ shannon f :=
  Law.H_mono h.reads

lemma shannon_eq {f : X → Y} {g : X → Z} (h : Refines f g) (k : Refines g f) :
    shannon f = shannon g :=
  le_antisymm (shannon_mono k) (shannon_mono h)

@[simp] lemma shannon_const (X : Type) [Alphabet X] (y : Y) :
    shannon (fun _ : X => y) = 0 :=
  Law.H_const _ _

@[simp] lemma shannon_id (X : Type) [Alphabet X] :
    shannon (id : X → X) = width X :=
  (Law.H_id _).trans (ent_unif X)

lemma shannon_injective {f : X → Y} (h : Function.Injective f) :
    shannon f = width X :=
  (shannon_eq (.of_injective h) .id).trans (shannon_id _)

lemma shannon_le_width (f : X → Y) :
    shannon f ≤ width X :=
  (shannon_mono .id).trans_eq (shannon_id _)

lemma shannon_le_target [Finite Y] (f : X → Y) :
    shannon f ≤ width Y := by
  let := Fintype.ofFinite Y
  rw [width, Nat.card_eq_fintype_card]
  exact Law.H_le_log_fintype _ _

lemma shannon_le_range (f : X → Y) :
    shannon f ≤ Real.log (Set.range f).ncard := by
  let := (Set.finite_range f).fintype
  rw [Set.ncard_eq_toFinset_card']
  exact Law.H_le_log_card_of_mem _ _ _ (by intro x _; simp)

lemma shannon_pair_le (f : X → Y) (g : X → Z) :
    shannon (fun x => (f x, g x)) ≤ shannon f + shannon g :=
  Law.H_pair_le _ _ _

lemma shannon_equiv [Alphabet Y] (e : X ≃ Y) (f : Y → Z) :
    shannon (fun x => f (e x)) = shannon f := by
  change (unif X).H (f ∘ e) = (unif Y).H f
  rw [← Law.H_map, map_unif]

@[simp] lemma shannon_fst (X Y : Type) [Alphabet X] [Alphabet Y] :
    shannon (Prod.fst : X × Y → X) = width X := by
  rw [shannon, unif_prod, Law.H, Law.map_fst_prod, ent_unif]

@[simp] lemma shannon_snd (X Y : Type) [Alphabet X] [Alphabet Y] :
    shannon (Prod.snd : X × Y → Y) = width Y := by
  rw [shannon, unif_prod, Law.H, Law.map_snd_prod, ent_unif]

lemma shannon_comp_fst (Y : Type) [Alphabet Y] (f : X → Z) :
    shannon (fun x : X × Y => f x.1) = shannon f := by
  change (unif (X × Y)).H (f ∘ Prod.fst) = (unif X).H _
  rw [unif_prod, ← Law.H_map, Law.map_fst_prod]

lemma shannon_comp_snd (Y : Type) [Alphabet Y] (f : X → Z) :
    shannon (fun x : Y × X => f x.2) = shannon f := by
  change (unif (Y × X)).H (f ∘ Prod.snd) = (unif X).H _
  rw [unif_prod, ← Law.H_map, Law.map_snd_prod]

lemma shannon_prod [Alphabet Y] (f : X → A) (g : Y → C) :
    shannon (Prod.map f g) = shannon f + shannon g := by
  unfold shannon Law.H
  rw [unif_prod, ← Law.ent_prod]
  exact congrArg Law.ent (Law.ext_avg fun _ => by simp only [Law.avg_map, Law.avg_prod]; rfl)

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.DiskExit.Lattice
section

/-!
# Exit disks for elliptic lattices

A finite collection of disks shares a continuous bound on the error at
the boundary. Interpolation gives a continuous loop from the chosen
lattice points and a fallback value.
-/

section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.DiskExit

open EllipticTwist CAT Metric Real MeasureTheory Filter
open scoped UpperHalfPlane Topology unitInterval

def Elliptic : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, 1/2 ≤ τ.im → ∀ r : ℝ, 0 < r →
    Disks (lat τ) r (C * τ.im * (τ.im + |log r|))

theorem approx : Approx := by
  intro h ch ε he
  obtain ⟨f, hf, he⟩ := poisson.exists_analytic zero_lt_one ch he
  exact ⟨f, hf, fun z hz => ⟨(he z hz).1.le, (he z hz).2.le⟩⟩

theorem Elliptic.of_estimates : Potential → Elliptic := by
  rintro ⟨C, hC, h⟩
  refine ⟨(4/π)*(C+1), by positivity, ?_⟩
  intro τ hτ r hr
  have hi := τ.im_pos
  obtain ⟨f, hf, he⟩ := h τ hτ
  refine (approx.disks hr hi (by positivity) hf fun w hw => he w r hr hw).mono ?_
  calc
    _ ≤ _ * _ * ((C+1) * (τ.im + |log r|)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [abs_nonneg (log r)]
    _ = _ := by ring

theorem lat_sep {τ : ℍ} (hτ : 1/2 ≤ τ.im) {m n : IntRow} (hne : m ≠ n) :
    1/2 ≤ dist (lat τ m) (lat τ n) := by
  simpa only [sub_eq_add_neg, lat_add, lat_neg, dist_eq_norm]
    using norm_lat hτ (sub_ne_zero.mpr hne)

/-- Finite simultaneous family of exit disks. -/
structure SimultaneousExit (X : Type*) (τ : ℍ) (r : ℝ) (x : X → ℂ) (B ε : ℝ) where
  d : ℂ → X → ℂ
  hol (i : X) : AnalyticOnNhd ℂ (fun z => d z i) (closedBall 0 1)
  zero : d 0 = x
  lower (z : ℂ) (hz : z ∈ closedBall 0 1) (i : X) (m : IntRow) :
    min r (dist (x i) (lat τ m)) ≤ dist (d z i) (lat τ m)
  moment (i : X) : ∫ z : Circle, ‖d z i - x i‖ ^ 2 ∂circleMeasure ≤ B
  q : Circle → ℝ
  nonneg (z : Circle) : 0 ≤ q z
  continuous_q : Continuous q
  small : ∫ z, q z ∂circleMeasure ≤ ε
  n : Circle → X → IntRow
  near (z : Circle) : q z < 1 → ∀ i, dist (d z i) (lat τ (n z i)) < 2 * r
  stable (z : Circle) : q z < 1 → ∀ᶠ w in 𝓝 z, n w = n z

variable {X : Type*} {τ : ℍ} {r : ℝ} {x : X → ℂ} {B ε : ℝ}

private theorem contB {f : ℂ → ℂ} (h : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    Continuous (fun z : Circle => f z) :=
  h.continuousOn.comp_continuous continuous_subtype_val
    fun z => sphere_subset_closedBall z.property

theorem Disks.cast [Finite X] (h : Disks (lat τ) r B)
    (hτ : 1/2 ≤ τ.im) (hr : 0 < r) (hr' : r ≤ 1/8) (x : X → ℂ) (he : 0 < ε) :
    Nonempty (SimultaneousExit X τ r x B ε) := by
  classical
  let := Fintype.ofFinite X
  let δ := ε / (Fintype.card X + 1 : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  choose f hol zero lower moment small using fun i => h (x i) _ hδ
  simp only [avg_eq_integral_one] at moment small
  let g (i : X) (z : Circle) := charge (lat τ) r (f i z)
  let q (z : Circle) := ∑ i, g i z
  have gp i z : 0 ≤ g i z := charge_nonneg ..
  have gc i : Continuous (g i) := (continuous_charge ..).comp (contB (hol i))
  have qc : Continuous q := continuous_finsetSum _ fun _ _ => gc _
  have pick (z : Circle) (i : X) :
      ∃ m, q z < 1 → dist (f i z) (lat τ m) < 2 * r := by
    by_cases hz : q z < 1
    · have : g i z ≤ q z :=
        Finset.single_le_sum (f := fun j => g j z) (fun j _ => gp j z)
          (Finset.mem_univ _)
      obtain ⟨m, hm⟩ := charge_lt hr (this.trans_lt hz)
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose n hn using pick
  refine ⟨⟨fun z i => f i z, hol, funext zero, fun z hz i => lower i z hz, moment,
    q, (fun z => Finset.sum_nonneg fun i _ => gp i z), qc, ?_, n,
    fun z hz i => hn z i hz, ?_⟩⟩
  · unfold q
    rw [integral_finsetSum _ fun i _ => loop_integrable (gc i)]
    calc
      _ ≤ ∑ _i : X, δ := Finset.sum_le_sum fun i _ => (small i).le
      _ ≤ ε := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp only [δ]
        rw [← mul_div_assoc]
        exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  · intro z hz
    have : ∀ᶠ w : Circle in 𝓝 z, ∀ i, dist (f i w) (lat τ (n z i)) < 2 * r :=
      eventually_all.mpr fun i =>
        ((contB (hol i)).dist continuous_const).continuousAt.eventually
          (gt_mem_nhds (hn z i hz))
    filter_upwards [this, qc.continuousAt.eventually (gt_mem_nhds hz)] with w h hq
    funext i
    by_contra ne
    have := (lat_sep hτ ne).trans (dist_triangle _ (f i w) _)
    rw [dist_comm _ (f i w)] at this
    linarith [hn w i hq, h i]

namespace SimultaneousExit

variable (P : SimultaneousExit X τ r x B ε)

theorem continuous_d (i : X) : Continuous (fun z : Circle => P.d z i) :=
  contB (P.hol i)

/-- Blend from successful knot state to fallback as failure charge rises. -/
def t (z : Circle) : I := Set.projIcc 0 1 zero_le_one (4 * P.q z - 1)

theorem continuous_t : Continuous P.t :=
  continuous_projIcc.comp ((continuous_const.mul P.continuous_q).sub continuous_const)

theorem t_zero (z : Circle) (h : P.q z ≤ 1/4) : P.t z = 0 :=
  Set.projIcc_of_le_left _ (by linarith)

theorem t_one (z : Circle) (h : 1/2 ≤ P.q z) : P.t z = 1 :=
  Set.projIcc_of_right_le _ (by linarith)

variable {Y Z : Type*} [MetricSpace Y] [Space Y] [MetricSpace Z] [Space Z]

/-- Continuous loop of knot states, with fallback, blended by a chord. -/
def loop (hit : (X → IntRow) → Y) (miss : Y) : C(Circle, Y) where
  toFun z := chord (hit (P.n z)) miss (P.t z)
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : P.q z < 1
    · have c : Continuous (fun w => chord (hit (P.n z)) miss (P.t w)) :=
        continuous_chord continuous_const continuous_const P.continuous_t
      apply c.continuousAt.congr
      filter_upwards [P.stable z hz] with w hw
      rw [hw]
    · apply (continuousAt_const (y := miss)).congr
      filter_upwards [P.continuous_q.continuousAt.eventually
        (lt_mem_nhds (show 1/2 < P.q z by linarith))] with w hw
      rw [P.t_one w hw.le, chord_one]

variable {hit : (X → IntRow) → Y} {miss : Y} {z : Circle}

theorem loop_apply :
    P.loop hit miss z = chord (hit (P.n z)) miss (P.t z) := rfl

theorem of_loop₂ {hit' : (X → IntRow) → Z} {miss' : Z} {R : Y → Z → Prop}
    (hc : ∀ {a b : Y} {c d : Z}, R a c → R b d → ∀ u : I,
      R (chord a b u) (chord c d u))
    (hh : P.q z < 1 → R (hit (P.n z)) (hit' (P.n z)))
    (hm : 1/4 < P.q z → R miss miss') :
    R (P.loop hit miss z) (P.loop hit' miss' z) := by
  rw [loop_apply, loop_apply]
  rcases le_or_gt (P.q z) (1/4) with h | h
  · rw [P.t_zero z h, chord_zero, chord_zero]
    exact hh (by linarith)
  by_cases h' : P.q z < 1
  · exact hc (hh h') (hm h) _
  rw [P.t_one z (by linarith), chord_one, chord_one]
  exact hm h

theorem of_loop {R : Y → Prop} (hc : Geoconvex {y | R y})
    (hh : P.q z < 1 → R (hit (P.n z))) (hm : 1/4 < P.q z → R miss) :
    R (P.loop hit miss z) :=
  P.of_loop₂ (hit' := hit) (miss' := miss) (R := fun y _ => R y)
    (fun ha hb => hc ha hb) hh hm

theorem loop_mem {s : Set Y} (hc : Geoconvex s)
    (hh : P.q z < 1 → hit (P.n z) ∈ s) (hm : 1/4 < P.q z → miss ∈ s) :
    P.loop hit miss z ∈ s :=
  P.of_loop (R := fun y => y ∈ s) hc hh hm

end SimultaneousExit

end OAI.NumberTheory.Transcendence.Schanuel.DiskExit

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist.ThetaNorm
section

/-! # Theta norm estimates and local matrix factorization -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist

open UpperHalfPlane Filter
open scoped Topology

open MixedTate.Elliptic
open scoped Matrix

variable {τ : ℍ} {z : ℂ}

lemma away_lat : Away τ z ↔ z ∉ MixedTate.Elliptic.lat τ := by
  rw [mem_lat]
  constructor
  · rintro h ⟨a,b,e⟩
    apply h ![a,b]
    simp [← e, lat, arg, inc]
  · intro h n e
    exact h ⟨n 0, n 1, by simp [e, lat, arg, inc]⟩

lemma Away.ok (h : Away τ z) : z ∉ MixedTate.Elliptic.lat τ := away_lat.mp h
lemma Away.neg (h : Away τ z) : Away τ (-z) := away_lat.mpr (off_neg h.ok)
lemma Away.nz (h : Away τ z) : theta τ z ≠ 0 := theta_ne h.ok

lemma norm_ex (z : ℂ) : ‖ex z‖ = Real.exp (- (2 * Real.pi * z.im)) := by
  simp [ex, Complex.norm_exp, tatePeriod]

def weight (τ : ℍ) (z : ℂ) : ℝ := Real.pi * z.im ^ 2 / τ.im

def U (τ : ℍ) (z : ℂ) : ℝ := Real.exp (-weight τ z) * ‖theta τ z‖

lemma U_nonneg (τ : ℍ) (z : ℂ) : 0 ≤ U τ z :=
  mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

lemma U_pos (h : Away τ z) : 0 < U τ z :=
  mul_pos (Real.exp_pos _) (norm_pos_iff.mpr h.nz)

namespace U

lemma neg (τ : ℍ) (z) : U τ (-z) = U τ z := by
  simp [U, weight, theta_neg]

lemma one (τ : ℍ) : Function.Periodic (U τ) 1 := by
  intro z
  simp [U, weight, theta_one]

lemma tau (τ : ℍ) : Function.Periodic (U τ) τ := by
  intro z
  simp [U, weight, theta_tau, norm_ex, ← mul_assoc, ← Real.exp_add]
  left
  field_simp [τ.im_ne_zero]
  ring

open Set

private lemma slope_ne (z : ℂ) (hz : |z.re| ≤ 1 / 2) : dslope ex 0 z ≠ 0 := by
  obtain rfl | h := eq_or_ne z 0
  · rw [dslope_same, (ex_deriv _).deriv]
    simp
  rw [dslope_of_ne _ h, slope_def_field]
  simp [h, sub_eq_zero, ex_eq_one]
  rintro n rfl
  simp at h hz
  have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h
  linarith

private lemma ex_small (z : ℂ) (h : 1 / 4 ≤ z.im) : ‖ex z‖ ≤ 1 / 2 := by
  rw [norm_ex, Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  nlinarith [Real.add_one_le_exp (2 * Real.pi * z.im), Real.two_le_pi]

private lemma first_factor :
    ∃ B, 0 ≤ B ∧ ∀ z : ℂ, |z.re| ≤ 1 / 2 → 0 ≤ z.im → z ≠ 0 →
      Real.log ‖1 - ex z‖ ≤ B ∧
      min 0 (Real.log ‖z‖) - B ≤ Real.log ‖1 - ex z‖ := by
  have cp : IsCompact ((Icc (-(1/2)) (1/2)) ×ℂ (Icc 0 1)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨C,b⟩ := cp.exists_bound_of_continuousOn (f := fun z => Real.log ‖dslope ex 0 z‖)
    (by
      intro z hz
      have : ContinuousAt (dslope ex 0) z := by
        obtain rfl|h := eq_or_ne z 0
        · exact continuousAt_dslope_same.mpr (ex_ana _).differentiableAt
        · exact (continuousAt_dslope_of_ne h).mpr (ex_ana _).continuousAt
      exact (this.norm.log (norm_ne_zero_iff.mpr (slope_ne z (abs_le.mpr hz.1)))).continuousWithinAt)
  refine ⟨|C|+2, by positivity, ?_⟩
  intro z re im z0
  have fac : ‖1 - ex z‖ = ‖z‖ * ‖dslope ex 0 z‖ := by
    simpa [norm_sub_rev] using (congrArg norm (sub_smul_dslope ex 0 z)).symm

  have dp := norm_pos_iff.mpr (slope_ne z re)
  have zp := norm_pos_iff.mpr z0
  constructor
  · apply (Real.log_le_sub_one_of_pos (fac.symm ▸ mul_pos zp dp)).trans
    have : ‖ex z‖ ≤ 1 := by rw [norm_ex]; simp; positivity
    linarith [norm_sub_le (1 : ℂ) (ex z), norm_one (α := ℂ), abs_nonneg C]
  obtain h|h := le_total z.im 1
  · rw [fac, Real.log_mul zp.ne' dp.ne']
    specialize b z ⟨abs_le.mp re, im, h⟩
    rw [Real.norm_eq_abs, abs_le] at b
    linarith [min_le_right (0 : ℝ) (Real.log ‖z‖), le_abs_self C]
  · apply le_trans _ (Real.log_le_log (show 0 < 1 / 2 by norm_num) ?_)
    · rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]
      linarith [min_le_left (0 : ℝ) (Real.log ‖z‖), abs_nonneg C,
        Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    · linarith [norm_sub_norm_le (1 : ℂ) (ex z), ex_small z (by linarith),
        norm_one (α := ℂ)]

open Metric Poch

private lemma tail :
    ∃ B, 0 ≤ B ∧ ∀ q a : ℂ, ‖q‖ ≤ 1 / 2 → ‖a‖ ≤ 1 / 2 → |Real.log ‖P q a‖| ≤ B := by
  have cp := isCompact_closedBall (0 : ℂ) (1 / 2)
  obtain ⟨B,b⟩ := (cp.prod cp).exists_bound_of_continuousOn
    (f := fun p => Real.log ‖P p.1 p.2‖) (by
      rintro ⟨q,a⟩ ⟨hq,ha⟩
      simp at hq ha
      have v : ‖q‖ < 1 := by linarith
      exact ((P_joint v a).ana.continuousAt.norm.log
        (norm_ne_zero_iff.mpr (unit_ne v (by linarith)))).continuousWithinAt)
  refine ⟨|B|, abs_nonneg _, ?_⟩
  intro q a hq ha
  exact (b (q,a) ⟨by simpa using hq, by simpa using ha⟩).trans (le_abs_self _)

private lemma total (h : Away τ z) :
    Real.log (U τ z) = -weight τ z + Real.pi * z.im +
      Real.log ‖1 - ex z‖ + Real.log ‖P (ex τ) (ex (z + τ))‖ +
      Real.log ‖P (ex τ) (ex (τ-z))‖ - Real.log ‖tatePeriod‖ -
      2 * Real.log ‖P (ex τ) (ex τ)‖ := by
  rw [U, Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr h.nz), Real.log_exp]
  have v := h.nz
  rw [theta, P_rec (ex_lt τ), ← ex_add] at v ⊢
  simp at v

  simp only [norm_div, norm_mul, norm_neg, norm_pow]
  rw [Real.log_div, Real.log_mul, Real.log_mul, Real.log_mul, Real.log_mul, Real.log_pow,
    norm_ex, Real.log_exp]
  · simp; ring
  all_goals simp [v]

private lemma strip_est :
    ∃ C, 0 < C ∧ ∀ τ : ℍ, 1 / 2 ≤ τ.im →
    ∀ z : ℂ, |z.re| ≤ 1 / 2 → 0 ≤ z.im → z.im ≤ τ.im / 2 → Away τ z →
      Real.log (U τ z) ≤ C * τ.im ∧
      min 0 (Real.log ‖z‖) - C * τ.im ≤ Real.log (U τ z) := by
  obtain ⟨B,B0,F⟩ := first_factor
  obtain ⟨A,A0,T⟩ := tail
  refine ⟨Real.pi + (B + 4*A + |Real.log ‖tatePeriod‖|)*2, by positivity, ?_⟩
  intro τ Y z re lo hi h
  have q := ex_small τ (by simpa using show 1 / 4 ≤ τ.im by linarith)
  have a := abs_le.mp (T _ _ q q)
  have b := abs_le.mp (T _ _ q (ex_small (z+τ) (by simp; linarith)))
  have c := abs_le.mp (T _ _ q (ex_small (τ-z) (by simp; linarith)))
  specialize F z re lo (by simpa using h 0)
  have d : 0 ≤ weight τ z := div_nonneg (by positivity) τ.im_pos.le
  have e : weight τ z ≤ Real.pi * z.im := by
    apply (div_le_iff₀ τ.im_pos).mpr
    rw [mul_assoc, sq]
    gcongr
    linarith

  have f := abs_le.mp (le_refl |Real.log ‖tatePeriod‖|)
  have g := mul_le_mul_of_nonneg_left Y (show 0 ≤ B + 4*A + |Real.log ‖tatePeriod‖| by positivity)
  have i := mul_le_mul_of_nonneg_left (show z.im ≤ τ.im by linarith) Real.pi_pos.le
  rw [total h]
  constructor <;> linarith

private lemma reduce (τ : ℍ) (z : ℂ) :
    ∃ n, |(z - lat τ n).re| ≤ 1 / 2 ∧ |(z - lat τ n).im| ≤ τ.im / 2 := by
  let m := round (z.im / τ.im)
  let n := round (z.re - m * τ.re)
  refine ⟨![m,n], ?_⟩
  simp [lat,arg,inc,← sub_sub]
  constructor
  · simpa using abs_sub_round (z.re - m * τ.re)
  · have h : |z.im / τ.im - (m : ℝ)| ≤ 1 / 2 := abs_sub_round _
    rw [div_sub' τ.im_ne_zero, mul_comm τ.im, abs_div, abs_of_pos τ.im_pos, div_le_iff₀ τ.im_pos] at h
    linarith

lemma periodic (τ : ℍ) (n) : Function.Periodic (U τ) (lat τ n) := by
  simpa [lat,arg,inc] using ((tau τ).zsmul (n 0)).add_period (((one τ).zsmul (n 1)))

structure Estimate where
  C : ℝ
  pos : 0 < C
  upper (τ : ℍ) (Y : 1 / 2 ≤ τ.im) (z : ℂ) : U τ z ≤ Real.exp (C * τ.im)
  lower (τ : ℍ) (Y : 1 / 2 ≤ τ.im) (z : ℂ) (h : ℝ) :
    0 ≤ h → Guard τ h z → Real.exp (-h - C * τ.im) ≤ U τ z

private lemma global_est :
    ∃ C, 0 < C ∧ ∀ τ : ℍ, 1 / 2 ≤ τ.im →
    ∀ z : ℂ, Away τ z →
      ∃ n, Real.log (U τ z) ≤ C * τ.im ∧
        min 0 (Real.log ‖z - lat τ n‖) - C * τ.im ≤ Real.log (U τ z) := by
  obtain ⟨C,hC,e⟩ := strip_est
  refine ⟨C,hC,?_⟩
  intro τ Y z hz
  obtain ⟨n,a,b⟩ := reduce τ z
  refine ⟨n, ?_⟩
  rw [← (periodic τ n).sub_eq z]
  have h : Away τ (z - lat τ n) := fun m f => hz (m+n) (by rw [lat_add, ← f]; ring)
  obtain s|s := le_total 0 (z - lat τ n).im
  · exact e τ Y _ a s (abs_le.mp b).2 h
  · specialize e τ Y (-(z - lat τ n)) (by rwa [Complex.neg_re, abs_neg])
      (by rwa [Complex.neg_im, neg_nonneg]) (by rw [Complex.neg_im]; linarith [(abs_le.mp b).1])
      h.neg
    rwa [neg, norm_neg] at e

theorem estimate : Nonempty Estimate := by
  obtain ⟨C,hC,e⟩ := global_est
  refine ⟨⟨C,hC,?_,?_⟩⟩
  · intro τ Y z
    by_cases h : Away τ z
    · obtain ⟨n,a,b⟩ := e τ Y z h
      exact (Real.log_le_iff_le_exp (U_pos h)).mp a
    · rw [away_lat, not_not, ← theta_zero_iff] at h
      simp [U, h, (Real.exp_pos _).le]
  · intro τ Y z h hh g
    obtain ⟨n,a,b⟩ := e τ Y z g.away
    apply (Real.le_log_iff_exp_le (U_pos g.away)).mp
    apply le_trans _ b
    gcongr
    refine le_min (by linarith) ?_
    simpa [dist_eq_norm] using Real.log_le_log (Real.exp_pos _) (g n)

end U

theorem Potential.of_estimates : Potential := by
  obtain ⟨C,hC,e⟩ := U.global_est
  refine ⟨C,hC, ?_⟩
  intro τ Y
  refine ⟨theta τ, fun z => (joint_theta τ z).slice.differentiableAt, ?_⟩
  intro z δ hd sep
  have hz : Away τ z := fun n => dist_pos.mp (hd.trans_le (sep n))
  refine ⟨hz.nz, ?_⟩
  obtain ⟨n,a,b⟩ := e τ Y z hz
  have l : Real.log ‖theta τ z‖ - weight τ z = Real.log (U τ z) := by
    rw [U, Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr hz.nz), Real.log_exp]; ring

  rw [← l] at a b
  have h := Real.log_le_log hd (sep n)
  rw [dist_eq_norm] at h
  have k : -|Real.log δ| ≤ min 0 (Real.log ‖z - lat τ n‖) :=
    le_min (by simp) ((neg_abs_le _).trans h)
  unfold weight at a b
  rw [abs_le]
  constructor <;> linarith [abs_nonneg (Real.log δ)]

/-! ## Peel factory -/

open Matrix
open scoped Matrix.Norms.Elementwise ComplexConjugate

namespace Factory

private lemma null (A : Block) (h : A.det = 0) :
    ∃ x : Fin 2 → ℂ, ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 1 ∧ A *ᵥ x = 0 := by
  obtain ⟨x,hx,a⟩ := exists_mulVec_eq_zero_iff.mpr h
  have : 0 < ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
    by_cases h0 : x 0 = 0
    · have h1 : x 1 ≠ 0 := fun e => hx (by ext i; fin_cases i <;> assumption)
      positivity
    · positivity
  refine ⟨(Real.sqrt (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2))⁻¹ • x, ?_, by rw [mulVec_smul, a, smul_zero]⟩
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_inv, sq_abs,
    mul_pow, inv_pow, Real.sq_sqrt this.le]
  rw [← mul_add, inv_mul_cancel₀ this.ne']

private lemma pivot (A : Block) (h : A.det = 0) :
    ∃ V : Block, V ∈ unitary Block ∧ V.det = 1 ∧
      (∀ i j, ‖V i j‖ ≤ 1) ∧ ∀ i, (A * V) i 0 = 0 := by
  obtain ⟨x,hx,a⟩ := null A h
  let V := !![x 0, -conj (x 1); x 1, conj (x 0)]
  have c : x 0 * conj (x 0) + x 1 * conj (x 1) = 1 := by
    rw [Complex.mul_conj', Complex.mul_conj']
    exact_mod_cast hx
  have v : star V * V = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]
    · linear_combination c
    · ring
    · ring
    · linear_combination c
  refine ⟨V, ⟨v,mul_eq_one_comm.mp v⟩, ?_, ?_, ?_⟩
  · simp [V,det_fin_two]; linear_combination c
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [V] <;>
      nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
  · intro i
    simpa [Matrix.mul_apply, V, Fin.sum_univ_two, mulVec, dotProduct] using congrFun a i

structure Seed (n : ℕ) (M : ℝ) (f : ℂ → Block) : Prop where
  pos : 0 ≤ M
  hol (z : ℂ) (hz : ‖z‖ ≤ 1 / 4) (i j : Fin 2) : AnalyticAt ℂ (fun w => f w i j) z
  det_punct (z : ℂ) (hz : ‖z‖ ≤ 1 / 4) (hz0 : z ≠ 0) : (f z).det = z ^ n
  bd (z : ℂ) (hz : ‖z‖ = 1 / 4) (i j : Fin 2) : ‖f z i j‖ ≤ M

namespace Seed
variable {n : ℕ} {M : ℝ} {f : ℂ → Block}

lemma det (hf : Seed n M f) (z : ℂ) (hz : ‖z‖ ≤ 1 / 4) : (f z).det = z ^ n := by
  obtain h|h := ne_or_eq z 0
  · exact hf.det_punct z hz h
  subst z
  have c : ContinuousAt (fun z => (f z).det) 0 := by
    simp only [det_fin_two]
    exact (((hf.hol _ hz ..).mul (hf.hol _ hz ..)).sub
      ((hf.hol _ hz ..).mul (hf.hol _ hz ..))).continuousAt
  apply tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] (0 : ℂ)) c.continuousWithinAt
    ((continuousAt_id.pow n).continuousWithinAt)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.closedBall_mem_nhds 0 (by norm_num : (0:ℝ) < 1/4))] with z h g
  exact hf.det_punct z (by simpa using g) h

open Metric in
lemma bound (hf : Seed n M f) (z : ℂ) (hz : ‖z‖ ≤ 1 / 4) : ‖f z‖ ≤ M := by
  refine (Matrix.norm_le_iff hf.pos).mpr fun i j => ?_
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := closedBall (0 : ℂ) (1/4)) (f := fun z => f z i j) isBounded_closedBall
  · apply DifferentiableOn.diffContOnCl
    intro w hw
    exact (hf.hol w (by simpa [closure_closedBall] using hw) i j).differentiableAt.differentiableWithinAt
  · rw [frontier_closedBall _ (by norm_num)]
    exact fun w hw => hf.bd w (by simpa using hw) i j
  · exact subset_closure (by simpa using hz)

private lemma anads {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (dslope f 0) z := by
  obtain rfl|e := eq_or_ne z 0
  · exact ana_dslope h
  apply ((h.sub (analyticAt_const (v := f 0))).div analyticAt_id e).congr
  filter_upwards [eventually_ne_nhds e] with w hw
  simp [dslope_of_ne _ hw, slope_def_field]

lemma step (hf : Seed (n+1) M f) :
    ∃ u : Block, ∃ g : ℂ → Block, u ∈ unitary Block ∧ u.det = 1 ∧
      (∀ z, f z = g z * layer z * u) ∧ Seed n (8*M) g := by
  obtain ⟨V,u,d,b,h⟩ := pivot (f 0) (by rw [hf.det 0 (by norm_num)]; simp)
  let g (z : ℂ) : Block := Matrix.of fun i j =>
    if j = 0 then dslope (fun w => (f w * V) i 0) 0 z else (f z * V) i j
  have zero (z) (i) : g z i 0 * z = (f z * V) i 0 := by
    rw [mul_comm]
    simpa [g,h] using sub_smul_dslope (fun w => (f w * V) i 0) 0 z
  have e (z) : g z * layer z = f z * V := by
    ext i j
    rw [Matrix.mul_apply]
    fin_cases j <;> simp [layer, Fin.sum_univ_two, zero]
    simp [g]
  refine ⟨star V,g,⟨by simpa using u.2, by simpa using u.1⟩, ?_, ?_, ?_⟩
  · change Vᴴ.det = _
    simp [d]
  · intro z
    rw [e,mul_assoc,u.2,mul_one]
  refine ⟨mul_nonneg (by norm_num) hf.pos, ?_, ?_, ?_⟩
  · intro z hz i j
    have a (j) : AnalyticAt ℂ (fun w => (f w * V) i j) z := by
      simp only [Matrix.mul_apply,Fin.sum_univ_two]
      exact ((hf.hol z hz ..).mul analyticAt_const).add ((hf.hol z hz ..).mul analyticAt_const)
    by_cases hj : j = 0
    · simpa [g,hj] using anads (a 0)
    · simpa [g,hj] using a j
  · intro z hz zn
    apply mul_right_cancel₀ zn
    have de := congrArg Matrix.det (e z)
    rw [det_mul,det_mul,d,hf.det _ hz,show (layer z).det = z by simp [layer,det_fin_two],
      pow_succ, mul_one] at de
    exact de
  · intro z hz i j
    have a : ‖(f z * V) i j‖ ≤ 2 * M := by
      have c (k) : ‖f z i k * V k j‖ ≤ M := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (b k j)).trans (hf.bd _ hz i k)
      rw [Matrix.mul_apply, Fin.sum_univ_two, two_mul]
      exact (norm_add_le _ _).trans (add_le_add (c _) (c _))
    obtain rfl|hj := eq_or_ne j 0
    · rw [← zero, norm_mul,hz] at a
      linarith
    · simpa [g,hj] using a.trans (show _ ≤ 8*M by linarith [hf.pos])
set_option maxHeartbeats 1200000 in
theorem make {F : ℂ → Block} (hf : Seed 4 M f)
    (eqn : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 / 4 → z ^ 2 • F z = f z)
    {B} (b : 4096 * M ≤ B) :
    Nonempty (Peel F B) := by
  obtain ⟨u₃,_,h₃,d₃,e₃,s⟩ := (step (n := 3) hf)
  obtain ⟨u₂,_,h₂,d₂,e₂,s⟩ := (step (n := 2) s)
  obtain ⟨u₁,_,h₁,d₁,e₁,s⟩ := (step (n := 1) s)
  obtain ⟨u₀,g,h₀,d₀,e₀,s⟩ := (step (n := 0) s)
  refine ⟨⟨g, ![u₀,u₁,u₂,u₃], ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i; fin_cases i; exact h₀; exact h₁; exact h₂; exact h₃
  · intro i; fin_cases i; exact d₀; exact d₁; exact d₂; exact d₃
  · exact fun z hz i j => (s.hol z hz i j).differentiableAt
  · intro z hz
    rw [s.det z hz,pow_zero]
  · intro z hz
    exact (s.bound z hz).trans (by linarith)
  · intro z zn hz
    rw [eqn z zn hz,e₃,e₂,e₁,e₀]
    rfl

end Seed
end Factory

variable {p : Row} {h : ℝ}

lemma Off.w (hp : Off p) (τ : ℍ) : Away τ (arg τ p) := (away_iff _ _).mpr hp

lemma Off.neg (hp : Off p) : Off (-p) := fun n e => hp (-n) (by rw [inc_neg, ← e, neg_neg])

lemma Valid.neg (hp : Valid p) : Valid (-p) := by simpa [Valid] using Off.neg hp

lemma Valid.two (hp : Valid p) (τ : ℍ) : Away τ (arg τ (p + p)) := Off.w hp τ

lemma Away.plus (hz : Away τ z) (n) : Away τ (z + lat τ n) := fun m e =>
  hz (m + -n) (by rw [lat_add,lat_neg, ← e]; ring)

lemma Guard.neg (hz : Guard τ h z) : Guard τ h (-z) := by
  intro n
  simpa [lat_neg] using (show _ ≤ dist (-z) (-lat τ (-n)) by simpa using hz (-n))

lemma Guard.mono (hz : Guard τ h z) {k} (hk : h ≤ k) : Guard τ k z := fun n =>
  (Real.exp_le_exp.mpr (neg_le_neg hk)).trans (hz n)

lemma exp_half (h) : 2 * Real.exp (-(h+1)) ≤ Real.exp (-h) := by
  have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    _ ≤ Real.exp 1 * Real.exp (-(h+1)) := by gcongr
    _ = _ := by rw [← Real.exp_add]; ring_nf

lemma Guard.half (hp : Guard τ h (arg τ (p+p))) : Guard τ (h+1) (arg τ p) := by
  intro n
  have t := hp (n+n)
  rw [arg_add, lat_add] at t
  linarith [exp_half h, dist_add_add_le (arg τ p) (arg τ p) (lat τ n) (lat τ n)]

lemma Guard.near (hz : Guard τ h z) {w : ℂ} (hw : dist w z ≤ Real.exp (-(h+1))) :
    Guard τ (h+1) w := by
  intro n
  linarith [exp_half h, hz n, dist_triangle z w (lat τ n), dist_comm w z]

lemma tiny (Y : 1/2 ≤ τ.im) (hz : ‖z‖ ≤ 1/4) (n) : ‖z‖ ≤ dist z (lat τ n) := by
  obtain rfl|hne := eq_or_ne n 0
  · simp
  rw [dist_comm, dist_eq_norm]
  linarith [norm_sub_norm_le (lat τ n) z, norm_lat Y hne]

lemma tinyAway (Y : 1/2 ≤ τ.im) (hz : ‖z‖ ≤ 1/4) (hne : z ≠ 0) : Away τ z := fun n =>
  dist_pos.mp ((norm_pos_iff.mpr hne).trans_le (tiny Y hz n))

lemma sphereGuard (Y : 1/2 ≤ τ.im) (hz : ‖z‖ = 1/4) : Guard τ 2 z := by
  intro n
  apply le_trans _ (tiny Y hz.le n)
  have a := exp_half 1
  have b := exp_half 0
  norm_num at a b
  linarith

end OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist
end
end
end
