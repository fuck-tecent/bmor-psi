import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part073Phase
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part024RectField
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part100Height
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.UnitaryGroup
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part006QuasiAdditivePi
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part033TailLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part034VolumeLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part039Decoding
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part056Square
import Conjectures.Goldbach.OaiDec12B19Schanuel.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.ComplexGL.Basic
section

/-!
# Invertible complex matrices

Some symbol for complex gates, used in the Schanuel thermal argument.
These act by left multiplication (column vectors).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Matrix

abbrev ComplexGL (Q : Type) [Fintype Q] [DecidableEq Q] := GL Q ℂ

namespace ComplexGL

variable {Q R T : Type} [Fintype Q] [Fintype R] [Fintype T]
  [DecidableEq Q] [DecidableEq R] [DecidableEq T]

def wire (e : Q ≃ R) : ComplexGL Q ≃* ComplexGL R := Groups.glReindex e
def perm : Equiv.Perm Q →* ComplexGL Q := permMatrixHom.toHomUnits

def block : (Q → ComplexGL R) →* ComplexGL (Q × R) :=
  (wire (Equiv.prodComm ..)).toMonoidHom.comp glBlockDiagonal

def diag : (Q → ℂˣ) →* ComplexGL Q :=
  MonoidHom.toHomUnits
    { toFun := fun d => diagonal fun i => (d i : ℂ)
      map_one' := diagonal_one
      map_mul' := fun _ _ => (diagonal_mul_diagonal ..).symm }

def wave (f : Q → ℂ) : ComplexGL Q :=
  diag fun i => Units.mk0 _ (Complex.exp_ne_zero (f i))

def Uni (g : ComplexGL Q) : Prop := g.val ∈ Matrix.unitaryGroup Q ℂ

def additive {i j : Q} (h : i ≠ j) (c : ℂ) : ComplexGL Q where
  val := transvection i j c
  inv := transvection i j (-c)
  val_inv := by simp [transvection_mul_transvection_same i j h]
  inv_val := by simp [transvection_mul_transvection_same i j h]

@[simp] lemma wire_apply (e : Q ≃ R) (g : ComplexGL Q) (i j : R) :
    (wire e g).val i j = g.val (e.symm i) (e.symm j) := rfl

@[simp] lemma wire_symm (e : Q ≃ R) : (wire e).symm = wire e.symm := rfl

@[simp] lemma perm_apply (e : Equiv.Perm Q) (i j : Q) :
    (perm e).val i j = if i = e j then 1 else 0 := by
  simp [perm, Equiv.Perm.permMatrix, Equiv.symm_apply_eq]

@[simp] lemma block_apply (g : Q → ComplexGL R) (i j : Q × R) :
    (block g).val i j = if i.1 = j.1 then (g i.1).val i.2 j.2 else 0 := by
  simp [block, blockDiagonal_apply]

@[simp] lemma diag_val (d : Q → ℂˣ) :
    (diag d).val = diagonal fun i => (d i : ℂ) := rfl

@[simp] lemma wave_val (f : Q → ℂ) :
    (wave f).val = diagonal fun i => Complex.exp (f i) := rfl

@[simp] lemma additive_val {i j : Q} (h : i ≠ j) (c : ℂ) :
    (additive h c).val = transvection i j c := rfl

lemma kron_apply (g : ComplexGL Q) (h : ComplexGL R) (i j : Q × R) :
    (g.kronecker h).val i j = g.val i.1 j.1 * h.val i.2 j.2 := rfl

lemma kron_mul (g g' : ComplexGL Q) (h h' : ComplexGL R) :
    (g * g').kronecker (h * h') = g.kronecker h * g'.kronecker h' :=
  Groups.glTens.map_mul (g, h) (g', h')

lemma kron_inv (g : ComplexGL Q) (h : ComplexGL R) :
    (g⁻¹).kronecker (h⁻¹) = (g.kronecker h)⁻¹ := rfl

lemma perm_mul_apply (e : Equiv.Perm Q) (g : ComplexGL Q) (i j : Q) :
    (perm e * g).val i j = g.val (e.symm i) j := by
  simp [Matrix.mul_apply, ← Equiv.symm_apply_eq]

lemma mul_perm_apply (g : ComplexGL Q) (e : Equiv.Perm Q) (i j : Q) :
    (g * perm e).val i j = g.val i (e j) := by
  simp [Matrix.mul_apply]

lemma perm_conj (e : Equiv.Perm Q) (g : ComplexGL Q) :
    perm e * g * (perm e)⁻¹ = wire e g := by
  ext
  rw [← map_inv, mul_perm_apply, perm_mul_apply]
  rfl

lemma block_const (g : ComplexGL R) :
    block (fun _ : Q => g) = (1 : ComplexGL Q).kronecker g := by
  ext
  rw [kron_apply, block_apply]
  simp [Matrix.one_apply]

lemma wire_diag (e : Q ≃ R) (d : Q → ℂˣ) :
    wire e (diag d) = diag (d ∘ e.symm) := by
  ext; simp [diagonal_apply]

lemma wire_wave (e : Q ≃ R) (f : Q → ℂ) :
    wire e (wave f) = wave (f ∘ e.symm) :=
  wire_diag ..

lemma diag_kron (d : Q → ℂˣ) (d' : R → ℂˣ) :
    (diag d).kronecker (diag d') = diag (fun i => d i.1 * d' i.2) := by
  ext ⟨i,j⟩ ⟨i',j'⟩
  rw [kron_apply]
  simp [diagonal_apply, ite_mul, mul_ite, ite_and]
  split_ifs <;> rfl

lemma block_diag (d : Q → R → ℂˣ) :
    block (fun i => diag (d i)) = diag (Function.uncurry d) := by
  ext ⟨i,j⟩ ⟨i',j'⟩
  simp [diagonal_apply, ite_and]

lemma wave_kron (f : Q → ℂ) (f' : R → ℂ) :
    (wave f).kronecker (wave f') = wave (fun i => f i.1 + f' i.2) := by
  unfold wave
  rw [diag_kron]
  refine congrArg diag (funext fun i => Units.ext ?_)
  exact (Complex.exp_add ..).symm

lemma block_wave (f : Q → R → ℂ) :
    block (fun i => wave (f i)) = wave (Function.uncurry f) :=
  block_diag ..

@[simp] lemma wave_zero : wave (0 : Q → ℂ) = 1 := by ext; simp [diagonal_apply, Matrix.one_apply]

lemma wave_add (f g : Q → ℂ) : wave (f + g) = wave f * wave g := by
  apply Units.ext
  simp [Complex.exp_add, diagonal_mul_diagonal]

lemma wave_neg (f : Q → ℂ) : wave (-f) = (wave f)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← wave_add, neg_add_cancel, wave_zero])

@[simp] lemma additive_zero {i j : Q} (h : i ≠ j) : additive h 0 = 1 :=
  Units.ext (transvection_zero ..)

lemma additive_add {i j : Q} (h : i ≠ j) (c d : ℂ) :
    additive h (c + d) = additive h c * additive h d :=
  Units.ext (transvection_mul_transvection_same _ _ h c d).symm

lemma additive_neg {i j : Q} (h : i ≠ j) (c : ℂ) :
    additive h (-c) = (additive h c)⁻¹ := Units.ext rfl

lemma wire_additive (e : Q ≃ R) {i j : Q} (h : i ≠ j) (c : ℂ) :
    wire e (additive h c) = additive (e.injective.ne h) c := by
  ext a b
  obtain ⟨a,rfl⟩ := e.surjective a
  obtain ⟨b,rfl⟩ := e.surjective b
  simp [transvection, Matrix.one_apply, single]

lemma diag_additive {i j : Q} (h : i ≠ j) (c : ℂ) (d : Q → ℂˣ) :
    diag d * additive h c * (diag d)⁻¹ = additive h ((d i / d j : ℂ) * c) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext a b
  simp [transvection, mul_add, add_mul, single]

  refine congrArg₂ (· + ·) ?_ ?_
  · by_cases h : a = b <;> simp [Matrix.one_apply, h]
  · split
    · next hab =>
        rcases hab with ⟨rfl,rfl⟩
        field_simp
    · rfl

lemma uni_iff {g : ComplexGL Q} : g.Uni ↔ (g⁻¹).val = (g.val)ᴴ := by
  rw [Uni, mem_unitaryGroup_iff, star_eq_conjTranspose]
  exact ⟨fun h => g.inv_eq_of_mul_eq_one_right h, fun h => h ▸ g.mul_inv⟩

namespace Uni

protected lemma one : Uni (1 : ComplexGL Q) := (unitaryGroup Q ℂ).one_mem

protected lemma mul {g h : ComplexGL Q} (hg : g.Uni) (hh : h.Uni) : (g * h).Uni :=
  (unitaryGroup Q ℂ).mul_mem hg hh

protected lemma inv {g : ComplexGL Q} (hg : g.Uni) : (g⁻¹).Uni := by
  rw [uni_iff] at *
  rw [inv_inv, hg, conjTranspose_conjTranspose]

protected lemma perm (e : Equiv.Perm Q) : Uni (perm e) := by
  rw [uni_iff, ← map_inv]
  ext i j
  rw [perm_apply]
  simp [Equiv.eq_symm_apply, @eq_comm _ (e i) j]

protected lemma wire (e : Q ≃ R) {g : ComplexGL Q} (hg : g.Uni) : Uni (wire e g) := by
  rw [uni_iff, ← map_inv]
  ext; rw [wire_apply, uni_iff.mp hg]; simp

protected lemma kronecker {g : ComplexGL Q} {h : ComplexGL R} (hg : g.Uni) (hh : h.Uni) :
    Uni (g.kronecker h) := by
  rw [uni_iff, ← kron_inv]
  ext; rw [conjTranspose_apply, kron_apply, kron_apply, uni_iff.mp hg, uni_iff.mp hh]; simp

protected lemma block {g : Q → ComplexGL R} (hg : ∀ i, Uni (g i)) : Uni (block g) := by
  rw [uni_iff, ← map_inv]
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [block_apply, Pi.inv_apply, uni_iff.mp (hg _)]
  by_cases e : i = j
  · subst j
    simp
  · simp [e, Ne.symm e]

protected lemma diag {d : Q → ℂˣ} (h : ∀ i, ‖(d i : ℂ)‖ = 1) : Uni (diag d) := by
  rw [uni_iff, ← map_inv]
  ext i j
  rw [diag_val]
  by_cases e : i = j
  · subst j; simp [Complex.inv_def, Complex.normSq_eq_norm_sq, h]
  · simp [e, Ne.symm e]

protected lemma wave {f : Q → ℂ} (h : ∀ i, (f i).re = 0) : Uni (wave f) := by
  apply Uni.diag
  intro i; simp [Complex.norm_exp, h]

end Uni
end ComplexGL

end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ComplexGL.Fourier
section

/-!
# ComplexGL Fourier step

The unitary conjugating the test diagonal to a translation.
This is the matrix computation `MatrixApprox.dft_change_idle`
with rows reindexed for each block and normalized by |Q|^(-1/2);
we directly use Mathlib character orthogonality in this form.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ComplexGL

open Matrix
open scoped ComplexConjugate

variable {Q B : Type} [Fintype Q] [DecidableEq Q] [AddCommGroup Q]
    [Fintype B] [DecidableEq B]

/-- Along the spectator index `B` the character labelling can vary. -/
theorem char_conj (χ : Q × B → Q → ℂ) (zero : ∀ i, χ i 0 = 1)
    (mul : ∀ i x y, χ i (x + y) = χ i x * χ i y)
    (sep : ∀ b i j, (∀ x, χ (i,b) x = χ (j,b) x) → i = j) :
    ∃ U : ComplexGL (Q × B), Uni U ∧ ∀ g : Q, ∀ z : ComplexGL (Q × B),
      z.val = Matrix.diagonal (fun i => χ i g) →
      z = U * (perm (Equiv.addRight g)).kronecker (1 : ComplexGL B) * U⁻¹ := by
  let μ i : AddChar Q ℂ := ⟨χ i, zero i, mul i⟩
  have sep' (b : B) (i j : Q) : μ (i,b) = μ (j,b) ↔ i = j :=
    ⟨fun h => sep b i j fun x => DFunLike.congr_fun h x,
     by rintro rfl; rfl⟩
  let s : ℂ := Real.sqrt (Fintype.card Q)
  have ss : s * s = Fintype.card Q := by
    simp [s, ← Complex.ofReal_mul]
  let U : Matrix (Q × B) (Q × B) ℂ := of fun i j =>
    if i.2 = j.2 then μ i j.1 / s else 0
  have hs : conj s = s := Complex.conj_ofReal _
  have hU : U * Uᴴ = 1 := by
    ext ⟨i,b⟩ ⟨j,c⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [U, ite_mul]
    by_cases h : c = b
    · subst c
      classical
      simp only [↓reduceIte, map_div₀, hs, div_mul_div_comm, ss, ← Finset.sum_div,
        ← AddChar.map_neg_eq_conj, ← AddChar.sub_apply]
      rw [AddChar.sum_eq_ite]
      simp [sub_eq_zero, sep', Matrix.one_apply, ite_div, Fintype.card_ne_zero]
    · simp [h, Matrix.one_apply, Ne.symm h]
  let V : ComplexGL (Q × B) := ⟨U, Uᴴ, hU, mul_eq_one_comm.mp hU⟩
  refine ⟨V, uni_iff.mpr rfl, fun g z hz => ?_⟩
  let P : Equiv.Perm (Q × B) := Equiv.prodCongr (Equiv.addRight g) (Equiv.refl B)
  have hperm : (perm (Equiv.addRight g)).kronecker (1 : ComplexGL B) = perm P := by
    ext ⟨i,b⟩ ⟨j,c⟩
    rw [kron_apply]
    by_cases h : i = j + g <;> simp [P, Matrix.one_apply, h]
  rw [hperm, eq_mul_inv_iff_mul_eq]
  ext i j
  rw [mul_perm_apply, Units.val_mul, hz, diagonal_mul]
  change χ i g * U i j = U i (P j)
  simp [U, μ, P, mul, mul_ite, mul_comm _ (χ i g), mul_div_assoc]

end OAI.NumberTheory.Transcendence.Schanuel.ComplexGL

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.DigitPhase.Digits
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.DigitPhase

open ComplexGL Complex

/-- The +,− copies are to ensure determinant one. -/
def digitPulse (n : ℕ) (z : ℂ) (a : Bits n) (i : Bits n × Fin 2) : ℂ :=
  if i.2 = 0 then z * i.1.val * a.val else -(z * i.1.val * a.val)

def digitPhase (n : ℕ) (z : ℂ) (a : Bits n) : ComplexGL (Bits n × Fin 2) :=
  wave (digitPulse n z a)

def tick (n : ℕ) : ℂ := 2 * Real.pi * I / (2 : ℂ)^n

@[simp] theorem re_tick (n : ℕ) : (tick n).re = 0 := by
  rw [tick, show (2 : ℂ)^n = ((2^n : ℝ):ℂ) by simp, div_ofReal_re]
  simp

theorem norm_tick (n : ℕ) : ‖tick n‖ ≤ 8 / 2^n := by
  simp [tick, abs_of_pos Real.pi_pos]
  gcongr
  linarith [Real.pi_le_four]

theorem digitPhase_congr (n : ℕ) {z w : ℂ} (h : exp z = exp w) :
    digitPhase n z = digitPhase n w := by
  funext a
  apply Units.ext
  simp only [digitPhase, wave_val]
  congr 1
  funext i
  unfold digitPulse
  have aux (u : ℂ) (m : ℕ) : exp (u * m) = exp u ^ m := by rw [mul_comm, exp_nat_mul]
  split <;> simp only [exp_neg, aux, h]

/-- At the point tick, the digit phase is a masked shear by this same digit. -/
theorem digitPhase_tick (n : ℕ) :
    ∃ U : ComplexGL (Bits n × Fin 2), Uni U ∧ ∀ a,
      digitPhase n (tick n) a =
        U * (perm (Equiv.addRight a)).kronecker (1 : ComplexGL (Fin 2)) * U⁻¹ := by
  let idx (i : Bits n × Fin 2) := if i.2 = 0 then i.1 else -i.1
  obtain ⟨U,hU,H⟩ := char_conj (fun i x => ZMod.stdAddChar (idx i * x))
    (by simp) (by simp [mul_add, AddChar.map_add_eq_mul])
    (fun b i j h => by
      have h := ZMod.injective_stdAddChar (h 1)
      by_cases e : b = 0 <;> simpa [idx, e] using h)
  refine ⟨U,hU,fun a => H _ _ ?_⟩
  rw [digitPhase, wave_val]
  congr 1
  funext i
  let j : ℤ := (if i.2 = 0 then (i.1.val:ℤ) else -(i.1.val:ℤ)) * a.val
  have hj : (j : Bits n) = idx i * a := by simp [j, idx]
  rw [← hj, ZMod.stdAddChar_coe]
  congr 1
  simp only [j, digitPulse, tick]
  split <;> push_cast <;> ring

end OAI.NumberTheory.Transcendence.Schanuel.DigitPhase

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Basic
section

noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit CAT Filter ComplexGL
open scoped Topology

local instance {V W : Type} [Alphabet V] [Alphabet W] :
    Alphabet (GateSystem.pair V W) := inferInstanceAs (Alphabet (V × W))
/-- Holomorphic disk of SL gates. -/
structure ComplexGL.HolomorphicDisk {X : Type} {Q : Type} [Fintype Q] [DecidableEq Q]
    (g : ℂ → X → ComplexGL Q) : Prop where
  continuousOn (x : X) (i j : Q) :
    ContinuousOn (fun z => (g z x).val i j) (Metric.closedBall 0 1)
  differentiableOn (x : X) (i j : Q) :
    DifferentiableOn ℂ (fun z => (g z x).val i j) (Metric.ball 0 1)
  det (z : ℂ) (hz : z ∈ Metric.closedBall 0 1) (x : X) :
    (g z x).val.det = 1

namespace MatrixAction

/-- Regularity test: single-entry unipotents with vanishing scalar parameter. -/
def Soft {X : Type} {Q : Type} [Fintype Q] [DecidableEq Q]
    (b : (X → ComplexGL Q) → ℝ) : Prop :=
  ∀ (r : X → ℂ) (i j : Q) (h : i ≠ j),
    Tendsto (fun c : ℂ => b (fun x => additive h (c * r x))) (𝓝 0) (𝓝 0)

/-- A incomplete isometric relation preserved by W and geodesic interpolation. -/
structure Link (D E : Type*) [MetricSpace D] [MetricSpace E]
    [Space D] [Space E] [WSpace D] [WSpace E] where
  Rel : D → E → Prop
  dist_eq : ∀ {a b : D} {c d : E}, Rel a c → Rel b d → dist a b = dist c d
  chord : ∀ {a b : D} {c d : E}, Rel a c → Rel b d →
    ∀ t, Rel (chord a b t) (chord c d t)
  center : ∀ {a : C(Circle,D)} {b : C(Circle,E)}, (∀ z, Rel (a z) (b z)) →
    Rel (wCenter a) (wCenter b)

abbrev Quart := Fin 2 × Fin 2

end MatrixAction

open scoped BigOperators

/-- Matched diagonal drift squared for wave (exponent has real part `d`). -/
def MatrixAction.driftSq (k : ℝ) {X Q : Type} [Fintype X] [Fintype Q] (d : X → Q → ℝ) : ℝ :=
  (2 / k ^ 2) * ((𝔼 x, 𝔼 q, (d x q)^2) - (𝔼 x, 𝔼 q, d x q)^2)

structure MatrixAction (A : StateSpace) (k C₀ : ℝ) where
  one_le_k : 1 ≤ k
  one_le_C : 1 ≤ C₀
  Room (X : Type) [Alphabet X]
    (Q : Type) [Alphabet Q] [Fintype Q] [DecidableEq Q] : Type 1
  [metricRoom : ∀ {X : Type} [Alphabet X] {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q],
    MetricSpace (Room X Q)]
  [catRoom : ∀ {X : Type} [Alphabet X] {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q],
    Space (Room X Q)]
  [wRoom : ∀ {X : Type} [Alphabet X] {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q],
    WSpace (Room X Q)]

  /-- Screen a classical state together with a quantum ghost at temperature t. -/
  screen {X : Type} [Alphabet X] (Q : Type) [Alphabet Q] [Fintype Q] [DecidableEq Q]
    (x : A X) (t : ℝ) : Room X Q
  dist_screen_sq {X : Type} [Alphabet X] (Q : Type) [Alphabet Q] [Fintype Q] [DecidableEq Q]
      (x y : A X) (t u : ℝ) :
    dist (screen Q x t) (screen Q y u) ^ 2 =
      dist x y ^ 2 + 2 * (t - u)^2 * width Q
  w_screen (X : Type) [Alphabet X] (Q : Type) [Alphabet Q] [Fintype Q] [DecidableEq Q]
      (t : ℝ) :
    WMap (fun x : A X => screen Q x t)

  /-- Gate action. -/
  turn {X : Type} [Alphabet X] {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
    (g : X → ComplexGL Q) : Room X Q → Room X Q
  turn_one {X : Type} [Alphabet X] {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
    (a : Room X Q) : turn 1 a = a
  turn_mul {X : Type} [Alphabet X] {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
      (g h : X → ComplexGL Q) (a : Room X Q) :
    turn (g * h) a = turn g (turn h a)
  isometry_turn {X : Type} [Alphabet X] {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
    (g : X → ComplexGL Q) : Isometry (turn g)
  w_turn {X : Type} [Alphabet X] {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
    (g : X → ComplexGL Q) : WMap (turn g)

  /-- Distance moved when screening. -/
  bill {X : Type} [Alphabet X] {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
    (x : A X) (t : ℝ) (g : X → ComplexGL Q) : ℝ
  bill_eq {X : Type} [Alphabet X] {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
      (x : A X) (t : ℝ) (g : X → ComplexGL Q) :
    bill x t g = dist (turn g (screen Q x t)) (screen Q x t)
  bill_run {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]
      {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
      (e : X ≃ Y) (x : A X) (t : ℝ) (g : Y → ComplexGL Q) :
    bill (run e x) t g = bill x t (g ∘ e)
  bill_wire {X : Type} [Alphabet X]
      {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
      {R : Type} [Alphabet R] [Fintype R] [DecidableEq R]
      (e : Q ≃ R) (x : A X) (t : ℝ) (g : X → ComplexGL Q) :
    bill x t (fun a => wire e (g a)) = bill x t g

  bill_spectator {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]
      {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
      (x : A X) (y : A Y) (t : ℝ) (g : X → ComplexGL Q) :
    bill ((Wiring.pack x y)) t (fun p => g p.1) = bill x t g
  bill_pack_sq {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]
      {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
      {R : Type} [Alphabet R] [Fintype R] [DecidableEq R]
      (x : A X) (y : A Y) (t : ℝ) (g : X → ComplexGL Q) (h : Y → ComplexGL R) :
    bill ((Wiring.pack x y)) t (fun p => (g p.1).kronecker (h p.2)) ^ 2 =
      bill x t g ^ 2 + bill y t h ^ 2
  bill_flipPair {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]
      {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
      (n : ℕ) (x : A (X × Y)) (t : ℝ) (g : Y → ComplexGL Q) :
    bill (A.flipPair n x) t (fun p => g p.2) = bill x t (fun p => g p.2)
  bill_anchor_uni {X : Type} [Alphabet X]
      {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
      (t : ℝ) {g : X → ComplexGL Q} (hg : ∀ a, Uni (g a)) :
    bill (A.anchor X t) t g = 0
  bill_anchor_wave_sq {X : Type} [Alphabet X] [Fintype X]
      {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
      (t : ℝ) (d : X → Q → ℂ) :
    bill (A.anchor X t) t (fun a => wave (d a)) ^ 2 =
      MatrixAction.driftSq k (fun a q => (d a q).re)

  /-- Holomorphic act centering, assuming ordinary unipotent continuity at each value. -/
  diskCenter {X : Type} [Alphabet X]
      {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
      (t : ℝ) {g : ℂ → X → ComplexGL Q} (hg : HolomorphicDisk g)
      (u : C(Circle, A X)) (hu : ∀ z, MatrixAction.Soft (Q := Q) (bill (u z) t)) :
    ∃ v : C(Circle, Room X Q), (∀ z : Circle, v z = turn (g z) (screen Q (u z) t)) ∧
      wCenter v = turn (g 0) (screen Q (wCenter u) t)
  /-- Continuity of gate action at any screening passing the same test. -/
  soft_tendsto {X : Type} [Alphabet X]
      {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
      (t : ℝ) (x : A X) (hx : MatrixAction.Soft (Q := Q) (bill x t))
      (g : X → ComplexGL Q) (hg : ∀ a, (g a).val.det = 1)
      (gg : ℕ → X → ComplexGL Q) (hgg : ∀ n a, (gg n a).val.det = 1)
      (h : ∀ a i j, Tendsto (fun n => (gg n a).val i j) atTop (𝓝 ((g a).val i j))) :
    Tendsto (fun n => turn (gg n) (screen Q x t)) atTop (𝓝 (turn g (screen Q x t)))

  /-- Add an extra ghost. -/
  pad {X : Type} [Alphabet X]
    {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
    (R : Type) [Alphabet R] [Fintype R] [DecidableEq R]
    (a : Room X Q) (t : ℝ) : Room X (Q × R)
  dist_pad_sq {X : Type} [Alphabet X] {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
      (R : Type) [Alphabet R] [Fintype R] [DecidableEq R]
      (a b : Room X Q) (t u : ℝ) :
    dist (pad R a t) (pad R b u) ^ 2 =
      dist a b ^ 2 + 2 * (t - u)^2 * width R
  w_pad (X : Type) [Alphabet X] (Q : Type) [Alphabet Q] [Fintype Q] [DecidableEq Q]
      (R : Type) [Alphabet R] [Fintype R] [DecidableEq R]
      (t : ℝ) :
    WMap (fun a : Room X Q => pad R a t)

  pad_turn {X : Type} [Alphabet X]
      {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
      (R : Type) [Alphabet R] [Fintype R] [DecidableEq R]
      (a : Room X Q) (t : ℝ) (g : X → ComplexGL Q) :
    pad R (turn g a) t = turn (fun x => (g x).kronecker 1) (pad R a t)
  pad_screen {X : Type} [Alphabet X]
      (Q : Type) [Alphabet Q] [Fintype Q] [DecidableEq Q]
      (R : Type) [Alphabet R] [Fintype R] [DecidableEq R]
      (x : A X) (t : ℝ) :
    pad R (screen Q x t) t = screen (Q × R) x t
  pad_bill_right {X : Type} [Alphabet X]
      (Q : Type) [Alphabet Q] [Fintype Q] [DecidableEq Q]
      {R : Type} [Alphabet R] [Fintype R] [DecidableEq R]
      (x : A X) (u t : ℝ) (g : X → ComplexGL R) :
    dist (turn (fun a => (1 : ComplexGL Q).kronecker (g a)) (pad R (screen Q x u) t))
      (pad R (screen Q x u) t) = bill x t g

  /-- Two-temperature thermal bit estimate. -/
  thermal {X : Type} [Alphabet X]
      (x : A X) {u t : ℝ} (hu : |u| ≤ 2) (ht : |t| ≤ 2)
      {a : ℝ} (ha : 0 ≤ a)
      {p q : MatrixAction.Quart} {i j : Fin 2} (hp : p ≠ q) (hi : i ≠ j) :
    let b := pad (Fin 2) (screen MatrixAction.Quart x u) t
    let h : (p,i) ≠ (q,j) := fun e => hp (congrArg Prod.fst e)
    dist (turn (fun _ => additive h (Real.exp (-a * k))) b) b ≤ C₀ * Real.exp (-a / C₀)

  /-- Mask: when simultaneous translation into a cold classical mask is free,
  the quantum translation identifies isometrically (including chords and W centers)
  with classical translation at the quantum temperature. -/
  mask (X : Type) [Alphabet X]
      (Q : Type) [Alphabet Q] [Fintype Q] [DecidableEq Q]
      [AddCommGroup Q]
      {l t : ℝ} (h : l ≤ t) :
    ∃ L : MatrixAction.Link (Room X Q) (A (X × Q)),
    ∀ (x : A X) (f : X → Q),
      run (shear f).symm ((Wiring.pack x (A.anchor Q l))) = (Wiring.pack x (A.anchor Q l)) →
      L.Rel
        (turn (fun a => perm (Equiv.addRight (f a))) (screen Q x t))
        (run (shear f).symm ((Wiring.pack x (A.anchor Q t))))

namespace MatrixAction

instance fieldsch19383p0 : OAI.schProjectionType (@metricRoom) := @metricRoom
instance fieldsch19383p1 : OAI.schProjectionType (@catRoom) := @catRoom
instance fieldsch19383p2 : OAI.schProjectionType (@wRoom) := @wRoom

/-- Frequencies, doubled with signs on a bit. -/
def pairFreq {Q : Type} (w : Q → ℂ) : Q × Fin 2 → ℂ :=
  fun i => if i.2 = 0 then w i.1 else -w i.1

/-- Act by a query. -/
def ticket (k : ℝ) {X Q : Type} [Fintype Q] [DecidableEq Q]
    (w : Q → ℂ) (z : X → ℂ) : X → ComplexGL (Q × Fin 2) :=
  fun a => wave (fun i => k * pairFreq w i * z a)

variable {A : StateSpace} {k C₀ : ℝ} (T : MatrixAction A k C₀)
  {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]
  {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
  {R : Type} [Alphabet R] [Fintype R] [DecidableEq R]

/-- Displacement by a phase query. -/
def fee (x : A X) (t : ℝ) (w : Q → ℂ) (z : X → ℂ) : ℝ :=
  T.bill x t (ticket k w z)

/-- Gate displacement in any Room. -/
def cost (a : T.Room X Q) (g : X → ComplexGL Q) : ℝ := dist (T.turn g a) a

lemma isometry_screen (X Q : Type) [Alphabet X] [Alphabet Q] [Fintype Q] [DecidableEq Q] (t : ℝ) :
    Isometry (fun x : A X => T.screen Q x t) := by
  apply Isometry.of_dist_eq
  intro x y
  have h := T.dist_screen_sq Q x y t t
  rw [sub_self, show (2:ℝ) * 0^2 * width Q = 0 by simp, add_zero] at h
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp h

@[simp] lemma dist_screen_same (x y : A X) (t : ℝ) :
    dist (T.screen Q x t) (T.screen Q y t) = dist x y :=
  (T.isometry_screen X Q t).dist_eq x y

lemma isometry_pad (X Q R : Type) [Alphabet X] [Alphabet Q] [Alphabet R]
    [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R] (t : ℝ) :
    Isometry (fun a : T.Room X Q => T.pad R a t) := by
  apply Isometry.of_dist_eq
  intro a b
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp [T.dist_pad_sq]

@[simp] lemma dist_turn (g : X → ComplexGL Q) (a b : T.Room X Q) :
    dist (T.turn g a) (T.turn g b) = dist a b :=
  (T.isometry_turn g).dist_eq ..

@[simp] alias projsch19383p3 := turn_one

@[simp] lemma turn_inv_turn (g : X → ComplexGL Q) (a : T.Room X Q) :
    T.turn g⁻¹ (T.turn g a) = a := by simp [← turn_mul]

@[simp] lemma turn_turn_inv (g : X → ComplexGL Q) (a : T.Room X Q) :
    T.turn g (T.turn g⁻¹ a) = a := by simp [← turn_mul]

section Cost

variable (a b : T.Room X Q) (g h : X → ComplexGL Q)

lemma cost_nonneg : 0 ≤ T.cost a g := dist_nonneg

lemma cost_zero_iff : T.cost a g = 0 ↔ T.turn g a = a := dist_eq_zero

@[simp] lemma cost_one : T.cost a 1 = 0 := by simp [cost_zero_iff]

@[simp] lemma cost_inv : T.cost a g⁻¹ = T.cost a g := by
  unfold cost
  rw [← T.dist_turn g, turn_turn_inv, dist_comm]

lemma cost_mul : T.cost a (g * h) ≤ T.cost a g + T.cost a h := by
  unfold cost
  rw [turn_mul]
  exact (dist_triangle _ (T.turn g a) _).trans_eq (by rw [dist_turn, add_comm])

lemma cost_dist : T.cost a g ≤ T.cost b g + 2 * dist a b := by
  unfold cost
  exact (dist_triangle4 _ (T.turn g b) b _).trans_eq (by rw [dist_turn, dist_comm b a]; ring)

lemma cost_mul_zero_left (hg : T.cost a g = 0) : T.cost a (g * h) = T.cost a h := by
  unfold cost
  rw [turn_mul, ← T.dist_turn g (T.turn h a) a, (T.cost_zero_iff a g).mp hg]

lemma cost_mul_zero_right (hh : T.cost a h = 0) : T.cost a (g * h) = T.cost a g := by
  unfold cost
  rw [turn_mul, (T.cost_zero_iff a h).mp hh]

lemma cost_conj (hg : T.cost a g = 0) : T.cost a (g * h * g⁻¹) = T.cost a h := by
  rw [cost_mul_zero_right, cost_mul_zero_left _ _ _ _ hg]
  rw [cost_inv, hg]

lemma cost_turn : T.cost (T.turn g a) h = T.cost a (g⁻¹ * h * g) := by
  simp [cost, turn_mul, ← T.dist_turn g⁻¹ (T.turn h (T.turn g a))]

lemma cost_lipschitz : LipschitzWith 2 (fun a => T.cost a g) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, NNReal.coe_ofNat]
  have h₁ := T.cost_dist x y g
  have h₂ := T.cost_dist y x g
  rw [dist_comm] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma cost_chord (s : unitInterval) :
    T.cost (chord a b s) g ≤ (1-s) * T.cost a g + s * T.cost b g := by
  unfold cost
  rw [(T.isometry_turn g).map_chord]
  exact dist_chord_le ..

end Cost

lemma cost_pad_left (R : Type) [Alphabet R] [Fintype R] [DecidableEq R]
    (a : T.Room X Q) (t : ℝ) (g : X → ComplexGL Q) :
    T.cost (T.pad R a t) (fun z => (g z).kronecker 1) = T.cost a g := by
  rw [cost, ← pad_turn]
  exact (T.isometry_pad X Q R t).dist_eq ..

lemma cost_pad_right (Q : Type) [Alphabet Q] [Fintype Q] [DecidableEq Q]
    (x : A X) (u t : ℝ) (g : X → ComplexGL R) :
    T.cost (T.pad R (T.screen Q x u) t) (fun z => (1 : ComplexGL Q).kronecker (g z)) =
      T.bill x t g := T.pad_bill_right ..

section Bill

variable (x y : A X) (t : ℝ) (g h : X → ComplexGL Q)

@[simp] lemma cost_screen : T.cost (T.screen Q x t) g = T.bill x t g := (T.bill_eq ..).symm

lemma bill_nonneg : 0 ≤ T.bill x t g := by rw [bill_eq]; exact dist_nonneg

lemma bill_zero_iff : T.bill x t g = 0 ↔ T.turn g (T.screen Q x t) = T.screen Q x t := by
  rw [bill_eq, dist_eq_zero]

@[simp] lemma bill_one : T.bill x t (1 : X → ComplexGL Q) = 0 := by simp [bill_zero_iff]

@[simp] lemma bill_inv : T.bill x t g⁻¹ = T.bill x t g := by
  rw [← cost_screen, cost_inv, cost_screen]

lemma bill_mul : T.bill x t (g * h) ≤ T.bill x t g + T.bill x t h := by
  simpa only [cost_screen] using T.cost_mul (T.screen Q x t) g h

lemma bill_dist : T.bill x t g ≤ T.bill y t g + 2 * dist x y := by
  simpa only [cost_screen, dist_screen_same] using
    T.cost_dist (T.screen Q x t) (T.screen Q y t) g

lemma bill_conj (hg : T.bill x t g = 0) :
    T.bill x t (g * h * g⁻¹) = T.bill x t h := by
  simp only [← cost_screen] at *
  exact T.cost_conj _ _ _ hg

lemma bill_lipschitz : LipschitzWith 2 (fun x => T.bill x t g) := by
  simp only [← cost_screen]
  simpa only [Function.comp_def, mul_one] using (T.cost_lipschitz g).comp (T.isometry_screen X Q t).lipschitzWith

lemma bill_chord (s : unitInterval) :
    T.bill (chord x y s) t g ≤ (1-s) * T.bill x t g + s * T.bill y t g := by
  simp only [← cost_screen]
  have e : T.screen Q (chord x y s) t = chord (T.screen Q x t) (T.screen Q y t) s :=
    (T.isometry_screen X Q t).map_chord ..
  rw [e]; exact T.cost_chord ..

end Bill

lemma screen_chord₂ (Q : Type) [Alphabet Q] [Fintype Q] [DecidableEq Q]
    (x y : A X) (t u : ℝ) (s : unitInterval) :
    T.screen Q (chord x y s) ((1-s)*t+s*u) =
      chord (T.screen Q x t) (T.screen Q y u) s := by
  have hs : 0 ≤ (s : ℝ) := s.2.1
  have hs' : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.2.2
  apply eq_chord
  · apply le_of_eq
    apply (sq_eq_sq₀ dist_nonneg (mul_nonneg hs dist_nonneg)).mp
    rw [dist_screen_sq, dist_chord_left, mul_pow (s : ℝ) (dist (T.screen Q x t) _),
      dist_screen_sq]
    ring
  · apply le_of_eq
    apply (sq_eq_sq₀ dist_nonneg (mul_nonneg hs' dist_nonneg)).mp
    rw [dist_screen_sq, dist_chord_right, mul_pow (1 - (s : ℝ)) (dist (T.screen Q x t) _),
      dist_screen_sq]
    ring

lemma bill_chord₂ (x y : A X) (t u : ℝ) (g : X → ComplexGL Q) (s : unitInterval) :
    T.bill (chord x y s) ((1-s)*t+s*u) g ≤
      (1-s)*T.bill x t g + s*T.bill y u g := by
  simp only [← cost_screen, screen_chord₂]
  exact T.cost_chord ..

lemma bill_spectator' (x : A X) (y : A Y) (t : ℝ) (g : Y → ComplexGL Q) :
    T.bill ((Wiring.pack x y)) t (fun p => g p.2) = T.bill y t g := by
  rw [← T.bill_spectator y x, ← run_swap x y, bill_run]
  rfl

lemma bill_const (x : A X) (y : A Y) (t : ℝ) (g : ComplexGL Q) :
    T.bill x t (fun _ => g) = T.bill y t (fun _ => g) :=
  (T.bill_spectator x y t (fun _ => g)).symm.trans
    (T.bill_spectator' x y t (fun _ => g))

lemma bill_const_uni (x : A X) (t : ℝ) {g : ComplexGL Q} (hg : Uni g) :
    T.bill x t (fun _ => g) = 0 := by
  rw [T.bill_const x (A.anchor X t)]
  exact T.bill_anchor_uni _ (fun _ => hg)

lemma turn_screen_const (x : A X) (t : ℝ) {g : ComplexGL Q} (hg : Uni g) :
    T.turn (fun _ => g) (T.screen Q x t) = T.screen Q x t :=
  (T.bill_zero_iff ..).mp (T.bill_const_uni x t hg)

lemma bill_const_conj (x : A X) (t : ℝ) (g : X → ComplexGL Q) {h : ComplexGL Q} (hh : Uni h) :
    T.bill x t (fun z => h * g z * h⁻¹) = T.bill x t g :=
  T.bill_conj x t (fun _ => h) g (T.bill_const_uni x t hh)

lemma bill_left (R : Type) [Alphabet R] [Fintype R] [DecidableEq R]
    (x : A X) (t : ℝ) (g : X → ComplexGL Q) :
    T.bill x t (fun z => (g z).kronecker (1 : ComplexGL R)) = T.bill x t g := by
  simpa only [pad_screen, cost_screen] using T.cost_pad_left R (T.screen Q x t) t g

lemma bill_right (Q : Type) [Alphabet Q] [Fintype Q] [DecidableEq Q]
    (x : A X) (t : ℝ) (g : X → ComplexGL R) :
    T.bill x t (fun z => (1 : ComplexGL Q).kronecker (g z)) = T.bill x t g := by
  simpa only [pad_screen, cost_screen] using T.cost_pad_right Q x t t g

section Ticket

variable (k : ℝ) (w w' : Q → ℂ) (z z' : X → ℂ)
omit [Alphabet X] [Alphabet Q]

@[simp] lemma ticket_zero : ticket k w (0 : X → ℂ) = 1 := by
  funext a
  simp [ticket, show (fun _ : Q × Fin 2 => (0:ℂ)) = 0 from rfl]

lemma ticket_add : ticket k w (z + z') = ticket k w z * ticket k w z' := by
  funext a
  unfold ticket
  rw [Pi.mul_apply, ← wave_add]
  congr 1; funext; simp [mul_add]

lemma ticket_neg : ticket k w (-z) = (ticket k w z)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← ticket_add, neg_add_cancel, ticket_zero]

lemma ticket_smul (c : ℂ) : ticket k w (c • z) = ticket k (c • w) z := by
  funext a
  unfold ticket
  congr 1; funext i
  by_cases h : i.2 = 0 <;> simp [pairFreq, h] <;> ring

lemma ticket_add_freq : ticket k (w + w') z = ticket k w z * ticket k w' z := by
  funext a
  unfold ticket
  rw [Pi.mul_apply, ← wave_add]
  congr 1; funext i
  by_cases h : i.2 = 0 <;> simp [pairFreq, h] <;> ring

lemma ticket_det (a : X) : (ticket k w z a).val.det = 1 := by
  simp [ticket, Matrix.det_diagonal, Fintype.prod_prod_type, Fin.prod_univ_two,
    pairFreq, ← Complex.exp_add]

end Ticket

section Fee

variable (x x' : A X) (y : A Y) (t : ℝ) (w w' : Q → ℂ) (z z' : X → ℂ)

lemma fee_nonneg : 0 ≤ T.fee x t w z := T.bill_nonneg ..

@[simp] lemma fee_zero : T.fee x t w 0 = 0 := by simp [fee]

lemma fee_add : T.fee x t w (z + z') ≤ T.fee x t w z + T.fee x t w z' := by
  rw [fee, ticket_add]; exact T.bill_mul ..

@[simp] lemma fee_neg : T.fee x t w (-z) = T.fee x t w z := by rw [fee, ticket_neg, bill_inv, fee]

lemma fee_sub : T.fee x t w (z - z') ≤ T.fee x t w z + T.fee x t w z' := by
  simpa only [sub_eq_add_neg, fee_neg] using T.fee_add x t w z (-z')

lemma fee_add_freq : T.fee x t (w + w') z ≤ T.fee x t w z + T.fee x t w' z := by
  rw [fee, ticket_add_freq]; exact T.bill_mul ..

lemma fee_smul (c : ℂ) : T.fee x t w (c • z) = T.fee x t (c • w) z := by
  rw [fee, ticket_smul, fee]

lemma fee_dist : T.fee x t w z ≤ T.fee x' t w z + 2 * dist x x' := T.bill_dist ..

lemma fee_lipschitz : LipschitzWith 2 (fun x : A X => T.fee x t w z) := T.bill_lipschitz t _

lemma fee_chord (s : unitInterval) :
    T.fee (chord x x' s) t w z ≤ (1-s) * T.fee x t w z + s * T.fee x' t w z :=
  T.bill_chord ..

lemma fee_chord₂ (u : ℝ) (s : unitInterval) :
    T.fee (chord x x' s) ((1-s)*t+s*u) w z ≤ (1-s) * T.fee x t w z + s * T.fee x' u w z :=
  T.bill_chord₂ ..

lemma fee_spectator :
    T.fee ((Wiring.pack x y)) t w (fun p => z p.1) = T.fee x t w z :=
  T.bill_spectator x y t (ticket k w z)

end Fee

lemma fee_spectator' (x : A X) (y : A Y) (t : ℝ) (w : Q → ℂ) (z : Y → ℂ) :
    T.fee ((Wiring.pack x y)) t w (fun p => z p.2) = T.fee y t w z :=
  T.bill_spectator' x y t (ticket k w z)

lemma fee_run (e : X ≃ Y) (x : A X) (t : ℝ) (w : Q → ℂ) (z : Y → ℂ) :
    T.fee (run e x) t w z = T.fee x t w (z ∘ e) :=
  T.bill_run e x t (ticket k w z)

lemma bill_mask [AddCommGroup Q] (x : A X) (f : X → Q) {l t : ℝ} (h : l ≤ t)
    (hf : run (shear f).symm ((Wiring.pack x (A.anchor Q l))) = (Wiring.pack x (A.anchor Q l))) :
    T.bill x t (fun a => perm (Equiv.addRight (f a))) =
      dist (run (shear f).symm ((Wiring.pack x (A.anchor Q t)))) ((Wiring.pack x (A.anchor Q t))) := by
  obtain ⟨L, hL⟩ := T.mask X Q h
  rw [bill_eq]
  apply L.dist_eq (hL x f hf)
  have e₀ : (shear (0 : X → Q)).symm = (idG : (GateSystem.Gate (X × Q) (X × Q))) := by
    apply Equiv.ext; intro p; change _ = p; simp
  have e₁ : (fun a => perm (Equiv.addRight ((0 : X → Q) a))) = 1 := by
    have e : Equiv.addRight (0 : Q) = 1 := by ext; simp
    funext a; simp [e]
  have ee (a : A (X × Q)) : run (shear (0 : X → Q)).symm a = a := by
    rw [e₀]; exact run_id a
  have H := hL x 0 (ee _)
  rw [ee, e₁, turn_one] at H
  exact H

section W

open Metric

lemma bill_holo (t : ℝ) {g : ℂ → X → ComplexGL Q} (hg : HolomorphicDisk g)
    (u : C(Circle, A X)) (hu : ∀ z, Soft (Q := Q) (T.bill (u z) t)) :
    Continuous (fun z : Circle => T.bill (u z) t (g z)) ∧
    T.bill (wCenter u) t (g 0) ≤ ∫ z : Circle, T.bill (u z) t (g z) ∂circleMeasure := by
  obtain ⟨v, hv, hv₀⟩ := T.diskCenter t hg u hu
  have m := T.w_screen X Q t
  let w : C(Circle, T.Room X Q) := ⟨_, m.continuous.comp u.continuous⟩
  simp only [bill_eq, ← hv, ← hv₀]
  rw [m.map u w (fun _ => rfl)]
  exact ⟨v.continuous.dist w.continuous, dist_wCenter_le v w⟩

lemma bill_center (t : ℝ) (g : X → ComplexGL Q) (u : C(Circle, A X)) :
    T.bill (wCenter u) t g ≤ ∫ z : Circle, T.bill (u z) t g ∂circleMeasure := by
  have m := T.w_screen X Q t
  let w : C(Circle, T.Room X Q) := ⟨_, m.continuous.comp u.continuous⟩
  have a := T.w_turn g
  let v : C(Circle, T.Room X Q) := ⟨_, a.continuous.comp w.continuous⟩
  simp only [bill_eq]
  rw [m.map u w (fun _ => rfl), a.map w v (fun _ => rfl)]
  exact dist_wCenter_le v w

variable {D : Type*} [TopologicalSpace D] [FirstCountableTopology D] {s : Set D}

lemma turn_continuousOn (x : A X) (t : ℝ) (hx : Soft (Q := Q) (T.bill x t))
    (g : D → X → ComplexGL Q)
    (hc : ∀ a i j, ContinuousOn (fun z => (g z a).val i j) s)
    (hd : ∀ z ∈ s, ∀ a, (g z a).val.det = 1) :
    ContinuousOn (fun z => T.turn (g z) (T.screen Q x t)) s := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro u z hz
  exact T.soft_tendsto t x hx (g z) (hd z z.2) (fun n => g (u n)) (fun n => hd _ (u n).2)
    (fun a i j => (hc a i j).domRestrict.continuousAt.tendsto.comp hz)

lemma bill_continuousOn (x : A X) (t : ℝ) (hx : Soft (Q := Q) (T.bill x t))
    (g : D → X → ComplexGL Q)
    (hc : ∀ a i j, ContinuousOn (fun z => (g z a).val i j) s)
    (hd : ∀ z ∈ s, ∀ a, (g z a).val.det = 1) :
    ContinuousOn (fun z => T.bill x t (g z)) s := by
  simp only [bill_eq]
  rw [continuousOn_iff_continuous_domRestrict]
  exact (T.turn_continuousOn x t hx g hc hd).domRestrict.dist continuous_const

lemma fee_continuousOn (x : A X) (t : ℝ) (w : Q → ℂ)
    (hx : Soft (Q := Q × Fin 2) (T.bill x t)) {f : D → X → ℂ}
    (hf : ∀ a, ContinuousOn (fun z => f z a) s) :
    ContinuousOn (fun z => T.fee x t w (f z)) s := by
  unfold fee
  refine T.bill_continuousOn x t hx (fun z => ticket k w (f z)) ?_
    (fun _ _ a => ticket_det ..)
  intro a i j
  by_cases h : i = j
  · subst j; simp only [ticket, wave_val, Matrix.diagonal_apply_eq]
    exact (continuousOn_const.mul (hf a)).cexp
  · simp only [ticket, wave_val, Matrix.diagonal_apply_ne _ h]
    exact continuousOn_const

lemma fee_holo (t : ℝ) (w : Q → ℂ) (u : C(Circle, A X))
    (hu : ∀ z, Soft (Q := Q × Fin 2) (T.bill (u z) t))
    (f : ℂ → X → ℂ)
    (hc : ∀ a, ContinuousOn (fun z => f z a) (closedBall 0 1))
    (hd : ∀ a, DifferentiableOn ℂ (fun z => f z a) (ball 0 1)) :
    Continuous (fun z : Circle => T.fee (u z) t w (f z)) ∧
    T.fee (wCenter u) t w (f 0) ≤ ∫ z : Circle, T.fee (u z) t w (f z) ∂circleMeasure := by
  refine T.bill_holo t (g := fun z => ticket k w (f z)) ?_ u hu
  exact {
    continuousOn a i j := by
      by_cases h : i = j
      · subst j; simp only [ticket, wave_val, Matrix.diagonal_apply_eq]
        exact (continuousOn_const.mul (hc a)).cexp
      · simp only [ticket, wave_val, Matrix.diagonal_apply_ne _ h]
        exact continuousOn_const
    differentiableOn a i j := by
      by_cases h : i = j
      · subst j; simp only [ticket, wave_val, Matrix.diagonal_apply_eq]
        exact ((differentiableOn_const _).mul (hd a)).cexp
      · simp only [ticket, wave_val, Matrix.diagonal_apply_ne _ h]
        exact differentiableOn_const _
    det _ _ _ := ticket_det .. }

end W

end MatrixAction

end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Drift
section

/-!
# Matched drift with classical control

Suppose the labels X of x can control a classical bit by p(X) when matched
to temperature t. Then on a quantum ghost at t the conditional permutation
if p, swap likewise fixes the state: commute the cold flip with
the controlled ghost swap controlled by the classical bit.

Consider a wave depending on p, changing sign under the swap (e.g. paired
frequencies ±w). It has exact matched drift. Here is a CAT proof, without a
holomorphic strip: all exponents of waves with exact drift form an additive
subgroup. Indeed drift is always an asymptotic slope lower bound, and squared
distance satisfies quadrilateral inequality, forcing closure. Split the given
exponent into label-independent terms conjugated by controlled swaps.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace MatrixAction

open Circuit CAT ComplexGL Alphabet
open scoped BigOperators

local instance {V W : Type} [Alphabet V] [Alphabet W] :
    Alphabet (GateSystem.pair V W) := inferInstanceAs (Alphabet (V × W))
variable {A : StateSpace} {k C₀ : ℝ} (T : MatrixAction A k C₀)
  {X : Type} [Alphabet X] {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]

lemma cost_parallelogram (a : T.Room X Q) {g h : X → ComplexGL Q} (c : Commute g h) :
    T.cost a (g*h) ^ 2 + T.cost a (g*h⁻¹) ^ 2 ≤
      2 * T.cost a g ^ 2 + 2 * T.cost a h ^ 2 := by
  have hdist : dist (T.turn g a) (T.turn h a) = dist (T.turn (g*h⁻¹) a) a := by
    rw [← T.dist_turn h⁻¹, turn_inv_turn, ← turn_mul, c.inv_right.eq]
  have p := cross_le a (T.turn g a) (T.turn h a) (T.turn (g*h) a)
  unfold cross at p

  have e : dist (T.turn g a) (T.turn (g*h) a) = dist a (T.turn h a) := by
    rw [turn_mul, dist_turn]
  have e' : dist (T.turn h a) (T.turn (g*h) a) = dist a (T.turn g a) := by
    rw [c.eq, turn_mul, dist_turn]
  rw [hdist, e, e', dist_comm a (T.turn g a), dist_comm a (T.turn h a),
    dist_comm a (T.turn (g*h) a)] at p
  unfold cost
  linarith

lemma bill_parallelogram (x : A X) (t : ℝ) {g h : X → ComplexGL Q} (c : Commute g h) :
    T.bill x t (g*h) ^ 2 + T.bill x t (g*h⁻¹) ^ 2 ≤
      2 * T.bill x t g ^ 2 + 2 * T.bill x t h ^ 2 := by
  simp only [← cost_screen]
  exact T.cost_parallelogram _ c

/-- Exponent has matched bill. -/
def Matched (x : A X) (t : ℝ) (d : X → Q → ℂ) : Prop :=
  T.bill x t (wave ∘ d) = T.bill (A.anchor X t) t (wave ∘ d)

lemma matched_const (x : A X) (t : ℝ) (d : Q → ℂ) :
    T.Matched x t (fun _ => d) :=
  T.bill_const ..

section Wave

omit [Alphabet X] [Alphabet Q] in
private lemma comp_add (d e : X → Q → ℂ) :
    wave ∘ (d + e) = wave ∘ d * (wave ∘ e) := funext fun _ => wave_add ..

omit [Alphabet X] [Alphabet Q] in
private lemma comp_neg (d : X → Q → ℂ) :
    wave ∘ (-d) = (wave ∘ d)⁻¹ := funext fun _ => wave_neg ..

lemma bill_anchor_wave_nsmul (t : ℝ) (n : ℕ) (d : X → Q → ℂ) :
    T.bill (A.anchor X t) t (wave ∘ (n • d)) =
      n * T.bill (A.anchor X t) t (wave ∘ d) := by
  let := Fintype.ofFinite X
  apply (sq_eq_sq₀ (T.bill_nonneg ..) (mul_nonneg (by positivity) (T.bill_nonneg ..))).mp
  simp only [Function.comp_def]
  rw [bill_anchor_wave_sq, mul_pow, bill_anchor_wave_sq]
  have h (x q) : ((n • d) x q).re = (n:ℝ) * (d x q).re := by simp
  unfold driftSq
  simp_rw [h, mul_pow (n:ℝ), ← Finset.mul_expect]
  ring

lemma bill_anchor_wave_le (x : A X) (t : ℝ) (d : X → Q → ℂ) :
    T.bill (A.anchor X t) t (wave ∘ d) ≤ T.bill x t (wave ∘ d) := by
  have h (n : ℕ) :
      T.bill x t (wave ∘ (n • d)) ≤ n * T.bill x t (wave ∘ d) := by
    induction n with
    | zero =>
      rw [zero_smul, show wave ∘ (0 : X → Q → ℂ) = 1 from funext fun _ => wave_zero]
      simp
    | succ n ih =>
      rw [add_smul, one_smul, comp_add, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact (T.bill_mul ..).trans (add_le_add ih le_rfl)
  by_contra! hlt
  obtain ⟨n, hn⟩ := exists_nat_gt
    (2 * dist (A.anchor X t) x /
     (T.bill (A.anchor X t) t (wave ∘ d) - T.bill x t (wave ∘ d)))
  have h₀ := T.bill_dist (A.anchor X t) x t (wave ∘ (n • d))
  rw [bill_anchor_wave_nsmul] at h₀
  linarith [(div_lt_iff₀ (sub_pos.mpr hlt)).mp hn, h n]

lemma bill_anchor_parallelogram (t : ℝ) (d e : X → Q → ℂ) :
    T.bill (A.anchor X t) t (wave ∘ (d + e)) ^ 2 +
      T.bill (A.anchor X t) t (wave ∘ (d - e)) ^ 2 =
    2 * T.bill (A.anchor X t) t (wave ∘ d) ^ 2 +
      2 * T.bill (A.anchor X t) t (wave ∘ e) ^ 2 := by
  let := Fintype.ofFinite X

  simp only [Function.comp_def, bill_anchor_wave_sq, driftSq, Pi.add_apply, Pi.sub_apply,
    Complex.add_re, Complex.sub_re, add_sq, sub_sq,
    Finset.expect_add_distrib, Finset.expect_sub_distrib]
  ring

variable {T} {x : A X} {t : ℝ} {d e : X → Q → ℂ}

lemma Matched.neg (hd : T.Matched x t d) : T.Matched x t (-d) := by
  unfold Matched
  rw [comp_neg, bill_inv, bill_inv]
  exact hd

lemma Matched.add (hd : T.Matched x t d) (he : T.Matched x t e) : T.Matched x t (d + e) := by
  have p :
      T.bill x t (wave ∘ (d + e)) ^ 2 + T.bill x t (wave ∘ (d - e)) ^ 2 ≤
        2 * T.bill x t (wave ∘ d) ^ 2 + 2 * T.bill x t (wave ∘ e) ^ 2 := by
    rw [comp_add, sub_eq_add_neg, comp_add, comp_neg]
    apply T.bill_parallelogram
    show _ * _ = _ * _
    rw [← comp_add, ← comp_add, add_comm]
  rw [hd, he, ← bill_anchor_parallelogram] at p
  apply le_antisymm _ (T.bill_anchor_wave_le ..)
  apply (sq_le_sq₀ (T.bill_nonneg ..) (T.bill_nonneg ..)).mp
  exact le_of_add_le_add_right (p.trans (add_le_add le_rfl
    (pow_le_pow_left₀ (T.bill_nonneg ..) (T.bill_anchor_wave_le ..) _)))

lemma Matched.sub (hd : T.Matched x t d) (he : T.Matched x t e) : T.Matched x t (d - e) :=
  sub_eq_add_neg d e ▸ hd.add he.neg

lemma Matched.wire (hd : T.Matched x t d) (σ : X → Equiv.Perm Q)
    (hb : T.bill x t (fun a => perm (σ a)) = 0) :
    T.Matched x t (fun a => d a ∘ (σ a).symm) := by
  let g : X → ComplexGL Q := fun a => perm (σ a)
  have e : wave ∘ (fun a => d a ∘ (σ a).symm) = g * (wave ∘ d) * g⁻¹ := by
    funext a
    exact ((perm_conj ..).trans (wire_wave ..)).symm
  have ha : T.bill (A.anchor X t) t g = 0 := T.bill_anchor_uni t fun a => Uni.perm _
  unfold Matched
  rw [e, T.bill_conj _ _ g _ hb, T.bill_conj _ _ g _ ha]
  exact hd

end Wave

/-- A statistic on X can control classical flips at t with no cost. It
suffices to test indicators factoring through the statistic. -/
def Switchable {S : Type} (x : A X) (t : ℝ) (s : X → S) : Prop :=
  ∀ p : X → Bool, (∀ a b, s a = s b → p a = p b) →
    run (byKey fun a => if p a then Equiv.swap false true else 1)
      ((Wiring.pack x (A.anchor Bool t))) = ((Wiring.pack x (A.anchor Bool t)))

variable {S : Type} {x : A X} {t : ℝ} {s : X → S}

/-- Switch any unitary involution by one classical mask. -/
lemma bill_switch (hs : Switchable x t s)
    (p : X → Bool) (hp : ∀ a b, s a = s b → p a = p b)
    (g : ComplexGL Q) (hu : Uni g) (hg : g * g = 1) :
    T.bill x t (fun a => if p a then g else 1) = 0 := by

  let f (b : Bool) := if b then g else 1
  let e := byKey fun a => if p a then Equiv.swap false true else 1
  have he : (fun ab : X × Bool => f (p ab.1)) =
      ((f ∘ Prod.snd) ∘ e) * (f ∘ Prod.snd) := by
    funext ⟨a,b⟩
    cases b <;> cases hp : p a <;> simp [f, e, hp, hg]
  have h : T.bill ((Wiring.pack x (A.anchor Bool t))) t (f ∘ Prod.snd) = 0 := by
    rw [Function.comp_def, T.bill_spectator' x _ _ f]
    apply T.bill_anchor_uni
    intro b
    unfold f
    split
    · exact hu
    · exact Uni.one
  change T.bill x t (fun a => f (p a)) = 0
  erw [← T.bill_spectator x (A.anchor Bool t), he]
  apply le_antisymm ((T.bill_mul ..).trans _) (T.bill_nonneg ..)
  erw [← bill_run, show run e ((Wiring.pack x (A.anchor Bool t))) = _ from hs p hp, h, add_zero]

lemma matched_single (hs : Switchable x t s)
    (p : X → Bool) (hp : ∀ a b, s a = s b → p a = p b)
    (d : Q → ℂ) (σ : Equiv.Perm Q) (hσ : σ * σ = 1)
    (hd : ∀ q, d (σ q) = -d q) :
    T.Matched x t (fun a => if p a then d else 0) := by
  let r (a : X) := if p a then σ else 1
  have hb : T.bill x t (fun a => perm (r a)) = 0 := by
    have h := T.bill_switch hs p hp (perm σ) (Uni.perm _) (by rw [← map_mul, hσ, map_one])
    simpa [r, apply_ite (⇑(perm (Q := Q)))] using h
  let d' (q : Q) := d q / 2
  have hm := T.matched_const x t d'
  have e : σ.symm = σ := inv_eq_of_mul_eq_one_left hσ
  have f : (fun a => if p a then d else 0) =
      (fun _ => d') - (fun a => d' ∘ (r a).symm) := by
    funext a q
    simp only [Pi.sub_apply, Function.comp_apply, r]
    split
    · simp only [d', e, hd]
      ring
    · exact (sub_self (d' q)).symm
  rw [f]
  exact hm.sub (hm.wire r hb)

lemma matched_pair (hs : Switchable x t s)
    (d : X → Q → ℂ) (hp : ∀ a b, s a = s b → d a = d b)
    (σ : Equiv.Perm Q) (hσ : σ * σ = 1)
    (hd : ∀ a q, d a (σ q) = -d a q) :
    T.Matched x t d := by
  classical
  let R := (Set.finite_range d).toFinset
  have h (r : Finset (Q → ℂ)) (hr : r ⊆ R) :
      T.Matched x t (fun a => if d a ∈ r then d a else 0) := by
    induction r using Finset.induction_on with
    | empty => simpa using T.matched_const x t (0 : Q → ℂ)
    | @insert z r hz ih =>
      obtain ⟨b, rfl⟩ : ∃ b, d b = z := by simpa [R, Set.mem_range] using hr (Finset.mem_insert_self z r)
      have hz' := T.matched_single hs (fun a => decide (d a = d b))
        (fun a c h => by rw [hp a c h]) (d b) σ hσ (hd b)
      simp only [decide_eq_true_eq] at hz'
      have hh := hz'.add (ih (Finset.Subset.trans (Finset.subset_insert (d b) r) hr))
      convert hh using 1
      funext a
      by_cases ha : d a = d b <;> simp [ha, hz]
  have hb := h R fun _ => id
  have e (a) : d a ∈ R := by simp [R]
  simpa [e] using hb

lemma matched_phase (hs : Switchable x t s)
    (w : Q → ℂ) {z : X → ℂ} (hz : ∀ a b, s a = s b → z a = z b) :
    T.fee x t w z = T.fee (A.anchor X t) t w z := by
  let d (a : X) (q : Q × Fin 2) := k * pairFreq w q * z a
  change T.Matched x t d
  let σ := Equiv.prodCongr (Equiv.refl Q) (Equiv.swap (0 : Fin 2) 1)
  apply T.matched_pair hs _ _ σ
  · apply Equiv.ext; intro ⟨a,b⟩; simp [σ]
  · intro a ⟨q,i⟩; fin_cases i <;> simp [σ, d, pairFreq]
  · intro a b h; funext; simp [d, hz a b h]

lemma fee_anchor_transfer (t u : ℝ) (w : Q → ℂ) (z : X → ℂ) :
    T.fee (A.anchor X t) t w z = T.fee (A.anchor X u) u w z := by
  let := Fintype.ofFinite X
  rw [← sq_eq_sq₀ (T.fee_nonneg ..) (T.fee_nonneg ..)]
  unfold fee ticket
  rw [bill_anchor_wave_sq, bill_anchor_wave_sq]

lemma fee_anchor_sq_le [Fintype X] (t : ℝ)
    {w : Q → ℂ} {z : X → ℂ} {b : X → ℝ} (h : ∀ a i, |(w i * z a).re| ≤ b a) :
    T.fee (A.anchor X t) t w z ^ 2 ≤ 2 * (𝔼 a, (b a)^2) := by
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one T.one_le_k
  unfold fee ticket
  rw [bill_anchor_wave_sq]
  unfold driftSq
  calc
    _ ≤ (2 / k^2) * (𝔼 a, k^2 * (b a)^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (sub_le_self _ (sq_nonneg _)).trans
      apply Finset.expect_le_expect; rintro a -
      apply Finset.expect_le Finset.univ_nonempty
      rintro ⟨i,j⟩ -
      dsimp only
      rw [mul_assoc, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_re, mul_pow]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply sq_le_sq.mpr
      apply le_trans _ (le_abs_self _)
      by_cases e : j = 0 <;> simpa [pairFreq, e, -Complex.mul_re] using h a i
    _ = _ := by rw [← Finset.mul_expect]; field_simp

lemma fee_anchor_sq [Fintype X] (t : ℝ)
    {w : Q → ℂ} (hw : ∀ i, ‖w i‖ ≤ 1) (z : X → ℂ) :
    T.fee (A.anchor X t) t w z ^ 2 ≤ 2 * (𝔼 a, ‖z a‖ ^ 2) :=
  T.fee_anchor_sq_le t fun _ i => (Complex.abs_re_le_norm _).trans
    ((norm_mul_le ..).trans ((mul_le_mul_of_nonneg_right (hw i) (norm_nonneg _)).trans_eq
      (one_mul _)))

lemma fee_anchor_le (t : ℝ)
    {w : Q → ℂ} {z : X → ℂ} {b : ℝ} (h : ∀ a i, |(w i * z a).re| ≤ b) :
    T.fee (A.anchor X t) t w z ≤ Real.sqrt 2 * b := by
  let := Fintype.ofFinite X
  have hb : 0 ≤ b := (abs_nonneg _).trans (h (Classical.ofNonempty) (Classical.ofNonempty))
  apply (sq_le_sq₀ (T.fee_nonneg ..) (by positivity)).mp
  refine (T.fee_anchor_sq_le t (b := fun _ => b) h).trans_eq ?_
  simp [mul_pow]

lemma bill_diag_bit (hs : Switchable x t id)
    (d : X → Fin 2 → ℂˣ) (hd : ∀ a, d a 0 * d a 1 = 1)
    (hu : ∀ a i, ‖(d a i : ℂ)‖ = 1) :
    T.bill x t (fun a => ComplexGL.diag (d a)) = 0 := by
  let e (a : X) (i : Fin 2) := (if i = 0 then id else Neg.neg) (Complex.log (d a 0))
  have he : wave ∘ e = fun a => ComplexGL.diag (d a) := by
    funext a
    apply congrArg (⇑ComplexGL.diag)
    funext i
    apply Units.ext
    change Complex.exp (e a i) = _
    have h₀ : (d a 0)⁻¹ = d a 1 := inv_eq_of_mul_eq_one_right (hd a)
    fin_cases i
    · exact Complex.exp_log (Units.ne_zero _)
    · simpa [e, Complex.exp_neg, Complex.exp_log] using congrArg (fun z : ℂˣ => (z : ℂ)) h₀
  have hm := T.matched_pair hs e (fun _ _ h => congrArg e h) (Equiv.swap 0 1)
    (by ext; simp)
    (by intro a i; fin_cases i <;> simp [e])
  rw [← he, hm, he]
  exact T.bill_anchor_uni _ (fun a => Uni.diag (hu a))

end MatrixAction
end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.LocalBound
section

/-!
# Local bounds for holomorphic matrix families

The assembly interface here covers the part of MH §F2–3 after
`MatrixAction.thermal`: tiny joint transvection on two ghosts (possibly
at different temperatures) ⇒ inexpensive bills for elementary gates
with tiny controlled entries ⇒ continuity and tiny-parameter bounds
for block holomorphic families close to the identity.

`diskBound` is just a constant; not optimized here. It does **not**
depend on the thermal scale k, number of blocks, label dimension, etc.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.MatrixAction

open Circuit ComplexGL Metric

def diskBound (C : ℝ) : ℝ := 256 * C / (1 - Real.exp (-1 / (2 * C)))

theorem diskBound_pos {C : ℝ} (hC : 0 < C) : 0 < diskBound C :=
  div_pos (by positivity) <| sub_pos.mpr <| Real.exp_lt_one_iff.mpr <|
    div_neg_of_neg_of_pos (by norm_num) (by positivity)

class LocalBound : Prop where
  /-- The regularity test automatically succeeds on switchable states.
  In particular, we can then use `diskCenter` and `fee_holo`. -/
  soft {A : StateSpace} {k C : ℝ} (T : MatrixAction A k C) {X : Type} [Alphabet X]
      {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
      {l u : ℝ} (hl : |l| ≤ 2) (hu : |u| ≤ 2)
      {x : A X} (hx : Switchable x l id) :
    Soft (Q := Q) (T.bill x u)
  /-- Cheap queries for a holomorphic SL(2) family in each block,
  all evaluated at a common label-dependent parameter. -/
  tiny_reel {A : StateSpace} {k C : ℝ} (T : MatrixAction A k C) {X : Type} [Alphabet X]
      {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
      {l u : ℝ} (hl : |l| ≤ 2) (hu : |u| ≤ 2)
      {x : A X} (hx : Switchable x l id)
      {g : ℂ → Q → ComplexGL (Fin 2)} (hg : HolomorphicDisk g)
      (hsmall : ∀ z ∈ closedBall (0:ℂ) 1, ∀ q i j, ‖((g z q).val - 1) i j‖ ≤ 1/10)
      {δ : X → ℂ} (hδ : ∀ a, ‖δ a‖ ≤ Real.exp (-k)) :
    T.bill x u (fun a => block (g (δ a))) ≤ diskBound C
  /-- Special case for phase queries. -/
  tiny_fee {A : StateSpace} {k C : ℝ} (T : MatrixAction A k C) {X : Type} [Alphabet X]
      {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
      {l u : ℝ} (hl : |l| ≤ 2) (hu : |u| ≤ 2)
      {x : A X} (hx : Switchable x l id)
      {w : Q → ℂ} (hw : ∀ q, ‖w q‖ ≤ 1)
      {z : X → ℂ} (hz : ∀ a, ‖z a‖ ≤ Real.exp (-4 * k)) :
    T.fee x u w z ≤ diskBound C

end OAI.NumberTheory.Transcendence.Schanuel.MatrixAction

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Spectrum
section

/-!
# Matched spectral displacement

At a matched anchor the bill is computed by singular values.
Corollaries include second moment bounds for block actions.

Together with Fee matching, deduces flow and entropy bounds (including
Fshift): cost is convex along product ray, bounded by cost on parallel
read ray at baseline plus constant. Switchable at the cold end for all
labels, hot end for read statistic, gives matching there. Hence the
boundedness, hence nonincrease. We record consequences for general states
as well (e.g. `fee_rise`).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open scoped Matrix Matrix.Norms.L2Operator BigOperators
open Spectrum

namespace ComplexGL

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- SVD choices. -/
def stave (g : ComplexGL Q) : LogSVD g.val :=
  LogSVD.choose g.val (Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨_, g.val_inv⟩)

def stageLeft (g : ComplexGL Q) : ComplexGL Q :=
  ⟨(stave g).left, (stave g).leftᴴ, (stave g).left_mul, (stave g).mul_left⟩

def stageRight (g : ComplexGL Q) : ComplexGL Q :=
  ⟨(stave g).right, (stave g).rightᴴ, (stave g).right_mul, (stave g).mul_right⟩

def pitch (g : ComplexGL Q) : Q → ℝ := (stave g).pitch

lemma uni_stageLeft (g : ComplexGL Q) : Uni (stageLeft g) := uni_iff.mpr rfl

lemma uni_stageRight (g : ComplexGL Q) : Uni (stageRight g) := uni_iff.mpr rfl

lemma svd (g : ComplexGL Q) :
    g = stageLeft g * wave (fun i => pitch g i) * stageRight g := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, wave_val]
  simp_rw [← Complex.ofReal_exp]
  exact (stave g).eq_mul

lemma log_det (g : ComplexGL Q) : Real.log ‖g.val.det‖ = ∑ i, pitch g i :=
  (stave g).log_det

lemma pitch_le_of {u v : ComplexGL Q} (hu : Uni u) (hv : Uni v)
    {d : Q → ℂ} {b : ℝ} (h : ‖(u * wave d * v).val‖ ≤ Real.exp b) (i : Q) :
    (d i).re ≤ b := by
  rw [Units.val_mul, CStarRing.norm_mul_mem_unitary _ hv, Units.val_mul,
    CStarRing.norm_mem_unitary_mul _ hu] at h
  rw [← Real.exp_le_exp]
  apply le_trans _ h
  simpa [Complex.norm_exp] using Matrix.norm_entry_le_l2_opNorm (wave d).val i i

lemma abs_pitch_le {g : ComplexGL Q} {b : ℝ} (h : ‖g.val‖ ≤ Real.exp b)
    (h' : ‖(g⁻¹).val‖ ≤ Real.exp b) (i : Q) :
    |pitch g i| ≤ b := by
  rw [svd g] at h h'
  rw [mul_inv_rev, mul_inv_rev, ← wave_neg, ← mul_assoc] at h'
  have u := uni_stageLeft g
  have v := uni_stageRight g
  rw [abs_le', and_comm]
  exact ⟨by simpa using pitch_le_of v.inv u.inv h' i, pitch_le_of u v h i⟩

end ComplexGL

namespace MatrixAction

open ComplexGL Alphabet

variable {A : StateSpace} {k C₀ : ℝ} (T : MatrixAction A k C₀)
  {X : Type} [Alphabet X] {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]

lemma bill_after_left_free (x : A X) (t : ℝ) (g h : X → ComplexGL Q)
    (hg : T.bill x t g = 0) :
    T.bill x t (g * h) = T.bill x t h := by
  rw [← cost_screen] at hg
  rw [← cost_screen, cost_mul_zero_left _ _ _ _ hg, cost_screen]

lemma bill_after_right_free (x : A X) (t : ℝ) (g h : X → ComplexGL Q)
    (hh : T.bill x t h = 0) :
    T.bill x t (g * h) = T.bill x t g := by
  rw [← cost_screen] at hh
  rw [← cost_screen, cost_mul_zero_right _ _ _ _ hh, cost_screen]

lemma bill_anchor_peel [Fintype X] (t : ℝ) {u v : X → ComplexGL Q}
    (hu : ∀ x, Uni (u x)) (hv : ∀ x, Uni (v x)) (d : X → Q → ℝ) :
    T.bill (A.anchor X t) t (u * (fun a => wave (fun i => d a i)) * v) ^ 2 =
      driftSq k d := by
  rw [bill_after_right_free _ _ _ _ _ (T.bill_anchor_uni t hv),
    bill_after_left_free _ _ _ _ _ (T.bill_anchor_uni t hu), bill_anchor_wave_sq]
  rfl

lemma bill_anchor_spectral [Fintype X] (t : ℝ) (g : X → ComplexGL Q) :
    T.bill (A.anchor X t) t g ^ 2 = driftSq k (pitch ∘ g) := by
  rw [← T.bill_anchor_peel t (fun x => uni_stageLeft (g x)) (fun x => uni_stageRight (g x))]
  congr 2
  exact funext fun x => svd (g x)

lemma bill_anchor_temp (t u : ℝ) (g : X → ComplexGL Q) :
    T.bill (A.anchor X t) t g = T.bill (A.anchor X u) u g := by
  let := Fintype.ofFinite X
  rw [← sq_eq_sq₀ (T.bill_nonneg ..) (T.bill_nonneg ..),
    bill_anchor_spectral, bill_anchor_spectral]

lemma bill_anchor_norm_sq [Fintype X] (t : ℝ) {g : X → ComplexGL Q} {b : X → ℝ}
    (h : ∀ x, ‖(g x).val‖ ≤ Real.exp (b x))
    (h' : ∀ x, ‖((g x)⁻¹).val‖ ≤ Real.exp (b x)) :
    T.bill (A.anchor X t) t g ^ 2 ≤ (2 / k^2) * 𝔼 x, b x ^ 2 := by
  rw [bill_anchor_spectral, driftSq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (sub_le_self _ (sq_nonneg _)).trans
  apply Finset.expect_le_expect
  intro x _
  apply Finset.expect_le Finset.univ_nonempty
  exact fun i _ => sq_le_sq.mpr ((abs_pitch_le (h x) (h' x) i).trans (le_abs_self _))

lemma bill_anchor_bound (t : ℝ) (g : X → ComplexGL Q) (B : ℝ)
    (h : ∀ x, ‖(g x).val‖ ≤ Real.exp B)
    (h' : ∀ x, ‖((g x)⁻¹).val‖ ≤ Real.exp B) :
    T.bill (A.anchor X t) t g ≤ 2 * B / k := by
  let := Fintype.ofFinite X
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨i⟩ := (inferInstance : Nonempty Q)
  have hB : 0 ≤ B := (abs_nonneg _).trans (abs_pitch_le (h x) (h' x) i)
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one T.one_le_k
  rw [← sq_le_sq₀ (T.bill_nonneg ..) (by positivity)]
  apply (T.bill_anchor_norm_sq t (b := fun _ => B) h h').trans
  simp
  field_simp
  nlinarith

variable {P : Type} [Alphabet P] [Fintype P] [DecidableEq P]

lemma bill_block_anchor_spectral [Fintype X] (t : ℝ) (g : X → P → ComplexGL Q) :
    T.bill (A.anchor X t) t (fun x => block (g x)) ^ 2 =
      driftSq k (fun x (i : P × Q) => pitch (g x i.1) i.2) := by
  rw [← T.bill_anchor_peel t
    (fun x => Uni.block (fun p => uni_stageLeft (g x p)))
    (fun x => Uni.block (fun p => uni_stageRight (g x p)))]
  congr 2
  funext x
  have w := block_wave (fun p i => pitch (g x p) i)
  unfold Function.uncurry at w
  rw [Pi.mul_apply, Pi.mul_apply, ← w, ← map_mul, ← map_mul]
  apply congrArg
  exact funext fun p => svd (g x p)

lemma bill_block_anchor_sq_le [Fintype X] (t : ℝ)
    {g : X → P → ComplexGL Q} {b : X → P → ℝ}
    (h : ∀ x p, ‖(g x p).val‖ ≤ Real.exp (b x p))
    (h' : ∀ x p, ‖((g x p)⁻¹).val‖ ≤ Real.exp (b x p)) :
    T.bill (A.anchor X t) t (fun x => block (g x)) ^ 2 ≤
      (2 / k^2) * 𝔼 x, 𝔼 p, b x p ^ 2 := by
  rw [bill_block_anchor_spectral, driftSq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (sub_le_self _ (sq_nonneg _)).trans
  apply Finset.expect_le_expect
  intro x _
  rw [← Finset.univ_product_univ, Finset.expect_product]
  apply Finset.expect_le_expect
  intro p _
  apply Finset.expect_le Finset.univ_nonempty
  exact fun i _ => sq_le_sq.mpr ((abs_pitch_le (h x p) (h' x p) i).trans (le_abs_self _))

/-! ## Monotonicity along flows -/

open Circuit CAT
open scoped NNReal

local instance {V W : Type} [Alphabet V] [Alphabet W] :
    Alphabet (GateSystem.pair V W) := inferInstanceAs (Alphabet (V × W))
lemma bill_ghost_dist (x : A X) (t u : ℝ) (g : X → ComplexGL Q) :
    T.bill x t g ≤ T.bill x u g + 2 * |t - u| * √(2 * width Q) := by
  have he : dist (T.screen Q x t) (T.screen Q x u) = |t-u| * √(2 * width Q) := by
    rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_screen_sq, dist_self, mul_pow,
      sq_abs, Real.sq_sqrt (mul_nonneg (by norm_num) (width_nonneg _))]
    ring
  simpa only [cost_screen, he, ← mul_assoc] using T.cost_dist (T.screen Q x t) (T.screen Q x u) g

lemma bill_flow_le (r : Ray (A X)) (x : A X) (t v : ℝ) (g : X → ComplexGL Q)
    (h : ∃ B, ∀ s, T.bill (r s) (v * s) g ≤ B)
    (u : ℝ≥0) :
    T.bill (r.flow u x) (t + v * u) g ≤ T.bill x t g := by
  obtain ⟨B,h⟩ := h
  let D := (B + 2 * dist x (r 0)) + 2 * |t| * √(2 * width Q)
  have hb (s : ℝ≥0) : T.bill (r.flow s x) (t + v * s) g ≤ D := by
    apply (T.bill_ghost_dist _ _ (v * s) _).trans
    rw [add_sub_cancel_right]
    apply add_le_add _ le_rfl
    apply (T.bill_dist _ (r s) _ _).trans
    have he := r.dist_flow_le s x (r 0)
    simp at he
    gcongr; exact h _
  by_contra! he
  let δ := T.bill (r.flow u x) (t + v * u) g - T.bill x t g
  obtain ⟨c, hc⟩ := exists_gt (max 1 ((D - T.bill x t g) / δ))
  obtain ⟨hc, hc'⟩ := max_lt_iff.mp hc
  have cp : 0 < c := by linarith
  let s : ℝ≥0 := ⟨u * c, by positivity⟩
  have us : (u:ℝ) ≤ s := le_mul_of_one_le_right u.2 hc.le
  let w : unitInterval := ⟨c⁻¹, by positivity, inv_le_one_of_one_le₀ hc.le⟩
  have e : (u:ℝ) = w * s := by change _ = c⁻¹ * (u * c : ℝ); field_simp
  have ef : r.flow u x = chord x (r.flow s x) w := by
    apply eq_chord
    · rw [dist_comm _ x, r.dist_flow, r.dist_flow, e, mul_assoc]
    · rw [r.dist_flow_time, r.dist_flow, dist_comm, NNReal.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr us), e]
      exact le_of_eq (by ring)
  have p := T.bill_chord₂ x (r.flow s x) t (t + v * s) g w
  rw [← ef, show (1 - (w:ℝ))*t + w*(t+v*s) = t+v*u by rw [e]; ring] at p
  have q := p.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hb s) w.2.1))
  rw [show (w:ℝ) = c⁻¹ from rfl] at q
  field_simp at q
  rw [div_lt_iff₀ (show 0 < δ from sub_pos.mpr he)] at hc'
  unfold δ at hc'
  linarith

lemma bill_shift_le (x : A X) (t s : ℝ) (g : X → ComplexGL Q) :
    T.bill (A.shift x s) (t + s) g ≤ T.bill x t g := by
  rw [StateSpace.shift_def]
  rcases Line.signs s with ⟨u,rfl⟩|⟨u,rfl⟩
  · rw [Line.shift_pos, ← one_mul (u:ℝ)]
    apply T.bill_flow_le
    exact ⟨T.bill (A.anchor X 0) 0 g, fun a => by rw [one_mul]; exact (T.bill_anchor_temp ..).le⟩
  · rw [Line.shift_neg, ← neg_one_mul (u:ℝ)]
    apply T.bill_flow_le
    exact ⟨T.bill (A.anchor X 0) 0 g, fun a => by rw [neg_one_mul]; exact (T.bill_anchor_temp ..).le⟩

lemma bill_shift (x : A X) (t s : ℝ) (g : X → ComplexGL Q) :
    T.bill (A.shift x s) (t + s) g = T.bill x t g := by
  apply le_antisymm (T.bill_shift_le ..)
  simpa using T.bill_shift_le (A.shift x s) (t+s) (-s) g

lemma fee_shift (x : A X) (t s : ℝ) (w : Q → ℂ) (z : X → ℂ) :
    T.fee (A.shift x s) (t + s) w z = T.fee x t w z :=
  T.bill_shift ..

section Switch

variable {S : Type}

omit [Alphabet X] in
lemma Switchable.of_refines {S' : Type} {x : A X} {t : ℝ} {s : X → S}
    (h : Switchable x t s) {s' : X → S'} (r : Refines s s') :
    Switchable x t s' :=
  fun p hp => h p (fun a b h => hp a b (r h))

omit [Alphabet X] in
lemma Switchable.shift {x : A X} {t : ℝ} {s : X → S}
    (h : Switchable x t s) (u : ℝ) :
    Switchable (A.shift x u) (t + u) s := by
  intro p hp
  rw [← A.shift_anchor, ← A.shift_pack, A.run_shift, h p hp]

lemma switchable_read (f : X → S) {t : ℝ} (ht : 0 ≤ t) :
    Switchable (A.read f t) t f := by
  intro p hp
  rw [← A.read_id _ ht, ← A.read_pair _ _ ht, A.run_read _ _ ht]
  let σ (x : X) := if p x then Equiv.swap false true else 1
  let g := Prod.map f (@id Bool)
  have h : Refines g (g ∘ (byKey σ).symm) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    obtain ⟨hf, rfl⟩ : f a = f c ∧ b = d := Prod.mk.inj h
    simp [g, hf, σ, hp _ _ hf]
  have d := A.dist_read_of_refines h ht
  rw [Function.comp_def, shannon_equiv, sub_self, mul_zero] at d
  exact (dist_eq_zero.mp (sq_eq_zero_iff.mp d)).symm

lemma switchable_read_cold (f : X → S) {t : ℝ} (ht : 0 ≤ t) :
    Switchable (A.read f t) 0 id := by
  let c : Bool → Unit := fun _ => ()
  have hc : A.read c t = A.anchor Bool 0 := by
    have h := A.dist_read_sq c ht le_rfl
    simp [c] at h
    exact h
  intro p _
  rw [← hc, ← A.read_pair _ _ ht, A.run_read _ _ ht]
  rfl

lemma fee_matched {x : A X} {t : ℝ} {s : X → S}
    (h : Switchable x t s) (w : Q → ℂ) {z : X → ℂ} (r : Refines s z) (u : ℝ) :
    T.fee x t w z = T.fee (A.anchor X u) u w z :=
  (T.matched_phase h w (fun _ _ h => r h)).trans (T.fee_anchor_transfer ..)

lemma fee_read (f : X → S) {t : ℝ} (ht : 0 ≤ t) (w : Q → ℂ) {z : X → ℂ} (r : Refines f z) (u : ℝ) :
    T.fee (A.read f t) t w z = T.fee (A.anchor X u) u w z :=
  T.fee_matched (switchable_read f ht) w r u

lemma fee_flow (x : A X) (t : ℝ) (f : X → S) (u : ℝ≥0) (w : Q → ℂ) (z : X → ℂ) :
    T.fee ((A.readRay f).flow u x) t w z ≤ T.fee x t w z := by
  conv_lhs => enter [3]; rw [← add_zero t, ← zero_mul (u:ℝ)]
  unfold fee
  apply T.bill_flow_le
  refine ⟨T.fee (A.anchor X 0) 0 w z, fun s => ?_⟩
  rw [zero_mul]
  exact le_of_eq (T.fee_matched (switchable_read_cold f s.2) w Refines.id 0)

lemma fee_flow_add (x : A X) (t : ℝ) (f : X → S) (u : ℝ≥0) (w : Q → ℂ) {z : X → ℂ}
    (r : Refines f z) :
    T.fee ((A.readRay f).flow u x) (t + u) w z ≤ T.fee x t w z := by
  rw [← one_mul (u:ℝ)]
  unfold fee
  apply T.bill_flow_le
  refine ⟨T.fee (A.anchor X 0) 0 w z, fun s => ?_⟩
  rw [one_mul]
  exact le_of_eq (T.fee_read f s.2 w r 0)

/-- Energy estimate comparing two ghost temperatures via query entropy. -/
lemma fee_rise (x : A X) {l t : ℝ} (hlt : l ≤ t)
    (w : Q → ℂ) (z : X → ℂ) :
    T.fee x t w z ≤ T.fee x l w z + 2 * (t - l) * √(shannon z) := by
  let u : ℝ≥0 := ⟨t-l, sub_nonneg.mpr hlt⟩
  apply (T.fee_dist _ ((A.readRay z).flow u x) _ _ _).trans
  have h := T.fee_flow_add x l z u w (Refines.refl _)
  rw [show l+(u:ℝ) = t from add_sub_cancel ..] at h
  rw [Ray.dist_flow, mul_assoc]
  exact add_le_add h le_rfl

lemma fee_ghost_mono (x : A X) {l t : ℝ} (hlt : l ≤ t)
    (w : Q → ℂ) (z : X → ℂ) :
    T.fee x l w z ≤ T.fee x t w z := by
  let u : ℝ≥0 := ⟨t-l, sub_nonneg.mpr hlt⟩
  rw [← T.fee_shift x l u, show l+(u:ℝ) = t from add_sub_cancel .., StateSpace.shift_def,
    Line.shift_pos, ← StateSpace.readRay_id]
  exact T.fee_flow ..

lemma fee_read_relative (f : X → S) {t : ℝ} (ht : 0 ≤ t)
    (w : Q → ℂ) (z : X → ℂ) :
    T.fee (A.read f t) t w z ≤ T.fee (A.anchor X t) t w z +
      2 * t * √(shannon (fun a => (f a, z a)) - shannon f) := by
  let g a := (f a, z a)
  apply (T.fee_dist _ (A.read g t) _ _ _).trans
  have r : Refines g f := Refines.fst
  have e : dist (A.read g t) (A.read f t) = t * √(shannon g - shannon f) := by
    rw [← sq_eq_sq₀ dist_nonneg (by positivity), A.dist_read_of_refines r ht,
      mul_pow, Real.sq_sqrt (sub_nonneg.mpr (shannon_mono r))]
  rw [T.fee_read g ht w Refines.snd t, dist_comm, e, ← mul_assoc]

end Switch

end MatrixAction

end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.FourthMoment
section

/-!
# Fourth moments of sums over sites

Elementary induction for a centered scalar observable on a finite space.
Written for the analytic matrix action construction (diagonal gates become sums
of independent copies at site scale).

Construct a MatrixIso for every sitewise gate, with determinant centered
(logarithmic absolute value centered to mean zero) and controlled by
the classical site labels. Other than diagonal dials the unitary factors
are inexpensive; the dials are admissible by the replication moments.
Their fourth moments are recorded for the match proof.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace MatrixAction.Replicas

open scoped BigOperators
open Finset

variable {X : Type*} [Fintype X] [Nonempty X]

def sum (f : X → ℝ) {n : ℕ} (x : Fin n → X) : ℝ := ∑ i, f (x i)

omit [Nonempty X] in
lemma step (f : X → ℝ) (n : ℕ) (p : ℝ → ℝ) :
    (𝔼 x : Fin (n+1) → X, p (sum f x)) =
      𝔼 i, 𝔼 x : Fin n → X, p (f i + sum f x) := by
  rw [← expect_product', univ_product_univ]
  symm
  exact Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (n+1) => X)) _ _ (by
    rintro ⟨i,x⟩
    simp [sum, Fin.sum_univ_succ])

lemma mean (n : ℕ) (f : X → ℝ) :
    (𝔼 x : Fin n → X, sum f x) = n * 𝔼 i, f i := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [step f n (fun t => t)]
    simp [expect_add_distrib, ih]; ring

variable {f : X → ℝ} (hf : 𝔼 i, f i = 0)
include hf

lemma second (n : ℕ) :
    (𝔼 x : Fin n → X, (sum f x)^2) = n * 𝔼 i, (f i)^2 := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [step f n (fun t => t^2)]
    simp [add_sq, expect_add_distrib, ← mul_expect, mean, hf, ih]; ring

lemma fourth (n : ℕ) :
    (𝔼 x : Fin n → X, (sum f x)^4) =
      n * (𝔼 i, (f i)^4) + 3 * n * (n - 1 : ℝ) * (𝔼 i, (f i)^2)^2 := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [step f n (fun t => t^4)]
    have poly (x y : ℝ) :
        (x+y)^4 = x^4 + 4*x^3*y + 6*x^2*y^2 + 4*x*y^3 + y^4 := by ring
    simp [poly, expect_add_distrib, ← mul_expect, ← expect_mul, mean, hf, ih, second hf]
    ring

end MatrixAction.Replicas

namespace Pattern

open Presentation Circuit Filter Alphabet Finset
open scoped BigOperators Topology

variable {ι : Type} {w : ThermalScale ι} (P : Pattern w)
  {X : Type} [Alphabet X] {Q : Type} [Alphabet Q] [Fintype Q]

def boxAvg [Finite X] (d : X → ℝ) : ℝ :=
  letI := Fintype.ofFinite X
  𝔼 a, d a

omit [Alphabet X] in
lemma boxAvg_eq [Fintype X] (d : X → ℝ) :
    boxAvg d = 𝔼 a, d a := by
  rename_i i
  unfold boxAvg
  rw [Subsingleton.elim (Fintype.ofFinite X) i]

abbrev screenReg (X Q : Type) [Alphabet X] [Alphabet Q] :=
  (GateSystem.pair (P.block X) (P.block Q))

def siteHeart (d : X → Q → ℝ) : X × Q → ℝ :=
  fun p => d p.1 p.2 - boxAvg (fun x => 𝔼 q, d x q)

omit [Alphabet Q] in
lemma siteHeart_mean [Fintype X] [Nonempty Q] (d : X → Q → ℝ) :
    𝔼 p, siteHeart d p = 0 := by
  rw [← univ_product_univ, expect_product]
  simp [siteHeart, boxAvg_eq, expect_sub_distrib]

def gateScore (d : X → Q → ℝ) (i : ι) (p : P.screenReg X Q i) : ℝ :=
  w.temp i * MatrixAction.Replicas.sum (siteHeart d) (P.zipEquiv X Q i p)

lemma gateScore_probe [Fintype X] (d : X → Q → ℝ) (i : ι) (r : ℝ → ℝ) :
    (𝔼 p, r (P.gateScore d i p)) =
      𝔼 x : P.Sites i → X × Q, r (w.temp i * MatrixAction.Replicas.sum (siteHeart d) x) := by
  exact Fintype.expect_equiv (show P.screenReg X Q i ≃ (P.Sites i → X × Q) from
    P.zipEquiv X Q i) _ _ (fun _ => rfl)

lemma gateScore_mean (d : X → Q → ℝ) (i : ι) : 𝔼 p, P.gateScore d i p = 0 := by
  let := Fintype.ofFinite X
  rw [gateScore_probe P d i (fun x => x), ← mul_expect, MatrixAction.Replicas.mean,
    siteHeart_mean, mul_zero, mul_zero]

lemma gateScore_second [Fintype X] (te : w.temp = w.eps) (d : X → Q → ℝ) :
    Tendsto (fun i => 𝔼 p, P.gateScore d i p ^ 2) w.U
      (𝓝 (2 / (P.k^2 * Real.log P.k) * 𝔼 p, siteHeart d p ^ 2)) := by
  refine (P.law.mul_const _).congr fun i => ?_
  rw [gateScore_probe P d i (fun x => x^2)]
  simp only [mul_pow, ← mul_expect]
  rw [MatrixAction.Replicas.second (siteHeart_mean d), te, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]

def rateFactor (P : Pattern w) := 2 / (P.k^2 * Real.log P.k)

lemma gateScore_fourth [Fintype X] (te : w.temp = w.eps) (d : X → Q → ℝ) :
    Tendsto (fun i => 𝔼 p, P.gateScore d i p ^ 4) w.U
      (𝓝 (3 * (P.rateFactor * 𝔼 p, siteHeart d p ^ 2)^2)) := by
  let m₂ := 𝔼 p, siteHeart d p ^ 2
  let m₄ := 𝔼 p, siteHeart d p ^ 4
  have h := ((((P.law.mul (w.eps_lim.pow 2)).mul_const (m₄ - 3*m₂^2))).add
    (((P.law.mul_const m₂).pow 2).const_mul 3))
  rw [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, zero_add] at h
  refine h.congr fun i => ?_
  rw [gateScore_probe P d i (fun x => x^4)]
  simp only [mul_pow, ← mul_expect]
  rw [MatrixAction.Replicas.fourth (siteHeart_mean d), te, Nat.cast_pow, Nat.cast_ofNat]
  dsimp [m₂,m₄]
  ring

lemma gateScore_admissible (te : w.temp = w.eps) (d : X → Q → ℝ) :
    MatrixIso.Admissible w.U (P.screenReg X Q).toFrame (P.gateScore d) where
  center := tendsto_const_nhds.congr (fun i => (P.gateScore_mean d i).symm)
  bdd := by
    let := Fintype.ofFinite X
    exact ⟨_, ((P.gateScore_second te d).eventually
      (ge_mem_nhds (lt_add_one _)))⟩

lemma gateScore_fourth_bdd (te : w.temp = w.eps) (d : X → Q → ℝ) :
    ∃ C, ∀ᶠ i in w.U, 𝔼 p, P.gateScore d i p ^ 4 ≤ C := by
  let := Fintype.ofFinite X
  exact ⟨_, (P.gateScore_fourth te d).eventually (ge_mem_nhds (lt_add_one _))⟩

lemma drift_eq [Fintype X] (d : X → Q → ℝ) :
    (2 / (P.k^2 * Real.log P.k) * 𝔼 p, siteHeart d p ^ 2) * Real.log P.k =
      MatrixAction.driftSq P.k d := by
  rw [mul_right_comm, ← univ_product_univ, expect_product]
  have : 2 / (P.k^2 * Real.log P.k) * Real.log P.k = 2 / P.k^2 := by
    field_simp [P.log_pos.ne', P.pos.ne']
  rw [this, MatrixAction.driftSq]
  congr 1
  simp [siteHeart, sub_sq, boxAvg_eq, expect_add_distrib, expect_sub_distrib,
    ← mul_expect, ← expect_mul]
  ring

end Pattern

/-! ## Recentering the site matrices -/

namespace ComplexGL

open Pattern Finset
open scoped BigOperators Matrix Kronecker

variable {Q R : Type} [Fintype Q] [Fintype R] [DecidableEq Q] [DecidableEq R]

def drone (g : ComplexGL Q) : ℝ := Real.log ‖g.val.det‖ / Fintype.card Q

lemma det_ne (g : ComplexGL Q) : g.val.det ≠ 0 := Matrix.det_ne_zero_of_left_inverse g.inv_val

lemma drone_mul (g h : ComplexGL Q) : drone (g*h) = drone g + drone h := by
  unfold drone
  rw [Units.val_mul, Matrix.det_mul, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (det_ne g)) (norm_ne_zero_iff.mpr (det_ne h)), add_div]

lemma drone_single {g : ComplexGL Q} (h : g.val.det = 1) : drone g = 0 := by simp [drone, h]

lemma drone_uni {g : ComplexGL Q} (h : Uni g) : drone g = 0 := by
  have e : g.val * g.valᴴ = 1 := h.2
  have d := congrArg (fun m => ‖Matrix.det m‖) e
  simp only [Matrix.det_mul, norm_mul, Matrix.det_conjTranspose, norm_star,
    Matrix.det_one, norm_one] at d
  have : ‖g.val.det‖ = 1 := by nlinarith [norm_nonneg g.val.det]
  simp [drone,this]

lemma drone_wire (e : Q ≃ R) (g : ComplexGL Q) : drone (wire e g) = drone g := by
  have h : (wire e g).val.det = g.val.det := Matrix.det_reindex_self e g.val
  simp only [drone,h,Fintype.card_congr e]

lemma drone_kron [Nonempty Q] [Nonempty R] (g : ComplexGL Q) (h : ComplexGL R) :
    drone (g.kronecker h) = drone g + drone h := by
  unfold drone
  have e := Matrix.det_kronecker g.val h.val
  change (g.kronecker h).val.det = _ at e
  rw [e,norm_mul, norm_pow, norm_pow, Real.log_mul
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (det_ne g)))
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (det_ne h))),
    Real.log_pow, Real.log_pow, Fintype.card_prod, Nat.cast_mul]
  field_simp

lemma drone_wave (d : Q → ℂ) : drone (wave d) = 𝔼 i, (d i).re := by
  simp [drone,Matrix.det_diagonal,← Complex.exp_sum,Complex.norm_exp,
    Complex.re_sum, expect_eq_sum_div_card]

variable {X Y : Type} [Finite X] [Finite Y]

/-- Recentered single-site matrix. -/
def bleach (g : X → ComplexGL Q) (x : X) : Matrix Q Q ℂ :=
  Complex.exp (-(boxAvg (drone ∘ g) : ℝ)) • (g x).val

lemma bleach_mul (g h : X → ComplexGL Q) (x : X) :
    bleach (g*h) x = bleach g x * bleach h x := by
  let := Fintype.ofFinite X
  simp only [bleach,boxAvg_eq,Pi.mul_apply,Function.comp_apply,drone_mul,
    expect_add_distrib,Units.val_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    ← Complex.exp_add]
  simp

lemma bleach_same (g : X → ComplexGL Q) (h : ∀ x, drone (g x) = 0) (x : X) :
    bleach g x = (g x).val := by simp [bleach,boxAvg,h]

lemma bleach_single (g : X → ComplexGL Q) (h : ∀ x, (g x).val.det = 1) (x : X) :
    bleach g x = (g x).val := bleach_same g (fun a => drone_single (h a)) x

lemma bleach_uni (g : X → ComplexGL Q) (h : ∀ x, Uni (g x)) (x : X) :
    bleach g x = (g x).val := bleach_same g (fun a => drone_uni (h a)) x

lemma bleach_one (x : X) : bleach (Q := Q) 1 x = 1 := bleach_uni (Q := Q) 1 (fun _ => Uni.one) x

lemma bleach_comp (e : X ≃ Y) (g : Y → ComplexGL Q) (x : X) :
    bleach (g ∘ e) x = bleach g (e x) := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  simp only [bleach,boxAvg_eq,Function.comp_apply]
  rw [Fintype.expect_equiv e _ (fun y => drone (g y)) (fun _ => rfl)]

lemma bleach_spectator [Nonempty Y] (g : X → ComplexGL Q) (p : X × Y) :
    bleach (fun z : X × Y => g z.1) p = bleach g p.1 := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  simp only [bleach,boxAvg_eq,← univ_product_univ,expect_product,Function.comp_apply]
  simp

lemma bleach_spectator' [Nonempty X] (g : Y → ComplexGL Q) (p : X × Y) :
    bleach (fun z : X × Y => g z.2) p = bleach g p.2 :=
  (bleach_comp (Equiv.prodComm ..) (fun z => g z.1) p).trans (bleach_spectator ..)

lemma bleach_wire (e : Q ≃ R) (g : X → ComplexGL Q) (x : X) (a b : Q) :
    bleach (fun z => wire e (g z)) x (e a) (e b) = bleach g x a b := by
  simp [bleach,boxAvg,drone_wire]

lemma bleach_kron [Nonempty Q] [Nonempty R] (g : X → ComplexGL Q) (h : X → ComplexGL R) (x : X) :
    bleach (fun z => (g z).kronecker (h z)) x = bleach g x ⊗ₖ bleach h x := by
  let := Fintype.ofFinite X
  ext i j
  simp [bleach,boxAvg_eq,drone_kron,expect_add_distrib,kron_apply,
    Complex.exp_add]
  ring

end ComplexGL

/-! ## Site-controlled gate matrices -/

namespace Pattern

open Presentation Circuit ComplexGL Alphabet MatrixApprox Matrix
open scoped Kronecker

variable {ι : Type} {w : ThermalScale ι} (P : Pattern w)
  {X : Type} [Alphabet X] {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]

def screenFlip (X Q : Type) [Alphabet X] [Alphabet Q] (i : ι) :
    P.screenReg X Q i ≃ (P.Sites i → Q) × P.block X i :=
  Equiv.prodComm ..

def gateMatrix (g : X → ComplexGL Q) (i : ι) :
    Matrix (P.screenReg X Q i) (P.screenReg X Q i) ℂ :=
  (blockDiagonal fun x : P.block X i =>
    piKronecker fun j => bleach g (x j)).submatrix (P.screenFlip ..) (P.screenFlip ..)

lemma gateMatrix_apply (g : X → ComplexGL Q) (i : ι) (p q : P.screenReg X Q i) :
    P.gateMatrix g i p q =
      if p.1 = q.1 then ∏ j, bleach g (p.1 j) (p.2 j) (q.2 j) else 0 := by
  rw [gateMatrix, submatrix_apply, blockDiagonal_apply]
  rfl

lemma gateMatrix_one (i : ι) :
    P.gateMatrix (1 : X → ComplexGL Q) i = 1 := by
  simp only [gateMatrix, bleach_one, piKronecker_one]
  have h : (fun _ : P.block X i => (1 : Matrix (P.Sites i → Q) (P.Sites i → Q) ℂ)) = 1 := rfl
  rw [h, blockDiagonal_one, submatrix_one_equiv]

lemma gateMatrix_mul (g h : X → ComplexGL Q) (i : ι) :
    P.gateMatrix (g*h) i = P.gateMatrix g i * P.gateMatrix h i := by
  simp only [gateMatrix, bleach_mul, piKronecker_mul]
  rw [blockDiagonal_mul, submatrix_mul_equiv]

lemma gateMatrix_uni (g : X → ComplexGL Q) (h : ∀ x, Uni (g x)) (i : ι) :
    P.gateMatrix g i ∈ unitaryGroup _ ℂ := by
  have inv : (P.gateMatrix g i)ᴴ = P.gateMatrix g⁻¹ i := by
    ext p q
    rw [conjTranspose_apply, gateMatrix_apply, gateMatrix_apply]
    by_cases e : p.1 = q.1
    · rw [ite_eq_left e.symm, ite_eq_left e, e, star_prod]
      apply Finset.prod_congr rfl
      intro j _
      rw [bleach_uni g h, bleach_uni g⁻¹ (fun x => (h x).inv), Pi.inv_apply,
        uni_iff.mp (h _), conjTranspose_apply]
    · rw [ite_eq_right (Ne.symm e), ite_eq_right e, star_zero]
  constructor <;>
    rw [Matrix.star_eq_conjTranspose, inv, ← gateMatrix_mul] <;> simp [gateMatrix_one]

lemma gateMatrix_dial (d : X → Q → ℝ) :
    P.gateMatrix (fun x => wave (fun i => d x i)) =
      MatrixIso.expDiag w.temp (P.screenReg X Q).toFrame (P.gateScore d) := by
  funext i
  ext p q
  rw [gateMatrix_apply, MatrixIso.expDiag, diagonal_apply]
  by_cases hx : p.1 = q.1
  · rw [ite_eq_left hx]
    by_cases he : p=q
    · subst q
      rw [ite_eq_left rfl, gateScore, mul_div_cancel_left₀ _ (w.temp_pos i).ne']
      unfold MatrixAction.Replicas.sum
      rw [Real.exp_sum, Complex.ofReal_prod]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      rw [bleach, wave_val, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul, ← Complex.exp_add]
      simp [siteHeart,drone_wave, Function.comp_def]
      congr 1
      ring
    · rw [ite_eq_right he]
      obtain ⟨j,hj⟩ : ∃ j, p.2 j ≠ q.2 j := by
        by_contra! h
        exact he (Prod.ext hx (funext h))
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [bleach,hj])
  · rw [ite_eq_right hx, ite_eq_right (show p ≠ q from fun h => hx (congrArg Prod.fst h))]

open scoped Matrix.Norms.L2Operator

def unitaryIso (A : ThermalReg w) (M : Mats A.toFrame A.toFrame) (h : ∀ i, M i ∈ unitaryGroup _ ℂ) :
    MatrixIso A A where
  mat := M
  back i := (M i)ᴴ
  ok := by
    have hh (i) : ‖M i‖ ≤ 1 := (CStarRing.norm_of_mem_unitary (h i)).le
    have ht (i) := (w.temp_pos i).le
    exact .tight (fun i => (h i).2) (fun i => (h i).1)
      (.of_norm_le ht (.of_forall hh))
      (.of_norm_le ht (.of_forall fun i => (norm_star (M i)).le.trans (hh i)))

lemma exists_gateIso (te : w.temp = w.eps) (g : X → ComplexGL Q) :
    ∃ d : (GateSystem.Gate (P.screenReg X Q) (P.screenReg X Q)), d.mat = P.gateMatrix g := by
  let u x := stageLeft (g x)
  let v x := stageRight (g x)
  let r x := pitch (g x)
  let A := P.screenReg X Q
  let U := unitaryIso A _ (P.gateMatrix_uni u (fun x => uni_stageLeft _))
  let V := unitaryIso A _ (P.gateMatrix_uni v (fun x => uni_stageRight _))
  let D := MatrixIso.dial A (P.gateScore_admissible te r)
  use (GateSystem.seq V (((GateSystem.seq D U))))
  have he : g = u * (fun x => wave (fun i => r x i)) * v :=
    funext fun x => svd _
  conv_rhs => rw [he]
  funext i
  rw [MatrixIso.mat_seq, MatrixIso.mat_seq, gateMatrix_mul, gateMatrix_mul, gateMatrix_dial]
  rfl

def gateIso (te : w.temp = w.eps) (g : X → ComplexGL Q) :
    (GateSystem.Gate (P.screenReg X Q) (P.screenReg X Q)) :=
  (exists_gateIso P te g).choose

variable (te : w.temp = w.eps)

lemma gateIso_mat (g : X → ComplexGL Q) :
    (P.gateIso te g).mat = P.gateMatrix g :=
  (exists_gateIso P te g).choose_spec

lemma gateIso_one :
    P.gateIso te (1 : X → ComplexGL Q) = idG := by
  apply MatrixIso.ext
  funext i
  rw [gateIso_mat, gateMatrix_one, MatrixIso.mat_idG]

lemma gateIso_mul (g h : X → ComplexGL Q) :
    P.gateIso te (g * h) = (GateSystem.seq (P.gateIso te h) (P.gateIso te g)) := by
  apply MatrixIso.ext
  funext i
  rw [MatrixIso.mat_seq, gateIso_mat, gateIso_mat, gateIso_mat, gateMatrix_mul]

lemma gateIso_dial (d : X → Q → ℝ) :
    P.gateIso te (fun x => wave (fun i => d x i)) =
      MatrixIso.dial (P.screenReg X Q) (P.gateScore_admissible te d) := by
  apply MatrixIso.ext
  rw [gateIso_mat, gateMatrix_dial, MatrixIso.mat_dial]

end Pattern

end OAI.NumberTheory.Transcendence.Schanuel

end
end
