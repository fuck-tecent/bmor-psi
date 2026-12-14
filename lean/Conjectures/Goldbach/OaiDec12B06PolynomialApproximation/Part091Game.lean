import Mathlib.Algebra.Module.Submodule.Union
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part063Samples
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part023PowBound
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part002PumpBound
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part040Spec
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part050Spec
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part059Exchange
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part062Interpolation
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part075MaskCost
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part084Joint

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Spec
section

/-!
# Bridge interface on raw stock

The stock here consists of a single scalar register with one dormant
bundle, not yet restricted and not tensored with other resources.
`BridgeStep` deforms it and requests arithmetic approximations on
the unit circle. For low models of the approximations:

* part of the stock is cashed in, retaining only a passive resource,
  with a large saving on the price;
* part remains active, realized using the next scalar register and a
  budgeted passive resource.

Everything is stated in base variables. Thus on either side of the
bridge the scalar register must be transformed by its chart.

This is our variant of the Bridge Lemma (§i12, i17–18) adapted to
the dual obstruction approach and our descent organization.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

open Filter Pace Seed Shape

variable {L : ℕ} {n τ : Type} [Fintype n]

section
variable (p : Pace L) (s : ℕ) (Y : Type) [Fintype Y] (b : Bundle)

abbrev stockShape : Shape := (scalarShape p s).prod (b.shape p Y)

def stock : (stockShape p s Y b).Idx → MvPolynomial (Vars L) ℂ :=
  tmul (scalar p s) (MvPolynomial.C ∘ b.tensor p Y)

def regularCost : ℝ :=
  (b.shape p Y).gather + (L : ℝ) ^ 10

def thinCost : ℝ :=
  (b.shape p Y).gather + (scalarShape p s).gather - R L

variable (e : n ↪ Lane L)

/-- Low model after spending the dormant bundle. Both restrictions are
over the polynomial ring. -/
def LowModel (T : Matrix n n ℂ)
    (X : (stockShape p s Y b).Idx → MvPolynomial (Vars L) ℂ) : Prop :=
  ∃ reg thin, X = reg + thin ∧
    (∃ (S : Shape) (f : S.Idx → ℂ), Passive L f p.light (regularCost p Y b) ∧
      Res (tmul (pump e (fun _ ↦ T) ∘ scalar p (s + 1)) (MvPolynomial.C ∘ f)) reg) ∧
    (∃ (S : Shape) (f : S.Idx → ℂ), Passive L f p.light (thinCost p s Y b) ∧
      Res (MvPolynomial.C ∘ f) thin)

def BridgeStep (views : (qbar →+* ℂ) → τ → Prop)
    (hi : Matrix n n ℂ) (lo : τ → Matrix n n ℂ) : Prop :=
  Boost.Deform views (fun v ↦ LowModel p s Y b e (lo v))
    (lam L ^ 4 * p.N) ((m L : ℝ) ^ 20 * p.N)
    (pump e (fun _ ↦ hi) ∘ stock p s Y b)

end

/-- Bridge steps available throughout the descent. -/
def AdmitsBridge (Y : Type) [Fintype Y] (views : (qbar →+* ℂ) → τ → Prop)
    (hi : Matrix n n ℂ) (lo : τ → Matrix n n ℂ) : Prop :=
  ∀ᶠ L in atTop, ∀ᶠ p in fast L, ∀ s < depth L,
    ∃ b : Bundle, b.Small p ∧
      ∀ e : n ↪ Lane L, BridgeStep p s Y b e views hi lo

/-- The exchange-to-bridge theorem. -/
def SwapToBridge : Prop :=
  ∀ {n τ Y : Type} [Fintype n] [Fintype Y] [DecidableEq Y]
    {views : (qbar →+* ℂ) → τ → Prop} {hi : Matrix n n ℂ} {lo : τ → Matrix n n ℂ},
    AdmitsSwap Y views hi lo → AdmitsBridge Y views hi lo

end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Link
section

/-!
# Bridge links in the assembly

The key obstruction given raw bridges will be proved by the descent.
To complete the obstruction, it remains to construct exchanges; this is
where the curve-specific inputs will enter.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

open Arith

def KeyFromBridge : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {n : Type} [Fintype n] [DecidableEq n]
    {i : RootI K} {cmp : Comparison K n} {S : Marks K}
    (D : KeyData i cmp S) {H L : ℕ}, 0 < H → 0 < L →
    ∀ {Y : Type} [Fintype Y],
      AdmitsBridge Y D.views (D.High H) (D.Low L) → ¬D.Unbounded

def KeyFromSwap : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {n : Type} [Fintype n] [DecidableEq n]
    {i : RootI K} {cmp : Comparison K n} {S : Marks K}
    (D : KeyData i cmp S) {H L : ℕ}, 0 < H → 0 < L →
    ∀ {Y : Type} [Fintype Y] [DecidableEq Y],
      AdmitsSwap Y D.views (D.High H) (D.Low L) → ¬D.Unbounded

theorem KeyFromSwap.assemblyStep (down : KeyFromBridge) (bridge : SwapToBridge) :
    KeyFromSwap := by
  intro K _ _ n _ _ i cmp S D H L hH hL Y _ _ swap
  exact down D hH hL (bridge swap)

end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Moment
section

/-!
# A moment-code degeneration

Move labels can act as pure translations on a suitable score assigned to
the positions. The positions used for input are chosen so the score is
injective there. Decode at destination by the first `n` moments of the
score, scaled by parameter `ξ`; encode by the inverse transform at
the input positions. Then each move induces precisely a triangular
Pascal matrix, degenerating simultaneously to identity at `ξ = 0`.
Encoder may be singular at zero, but not on the unit circle.

Here we give the linear algebra.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Moment

open scoped Matrix Matrix.Norms.Operator
open Seed Grid

variable {U V S : Type*}

/-! ## Function incidence matrices -/

section

variable {R T : Type*}

open Classical in
def send (R : Type*) [Zero R] [One R] (f : U → V) : Matrix V U R :=
  (1 : Matrix V V R).submatrix id f

open Classical in
def read (R : Type*) [Zero R] [One R] (f : U → V) : Matrix U V R :=
  (1 : Matrix V V R).submatrix f id

section
variable (R) [Zero R] [One R] [DecidableEq V]

theorem send_eq (f : U → V) : send R f = (1 : Matrix V V R).submatrix id f := by
  unfold send; congr!

theorem read_eq (f : U → V) : read R f = (1 : Matrix V V R).submatrix f id := by
  unfold read; congr!

theorem send_apply (f : U → V) (y x) : send R f y x = if y = f x then 1 else 0 := by
  rw [send_eq]; exact Matrix.one_apply

theorem read_apply (f : U → V) (x y) : read R f x y = if f x = y then 1 else 0 := by
  rw [read_eq]; exact Matrix.one_apply

end

section
variable [Semiring R]

theorem send_map [Semiring T] (f : U → V) (g : R →+* T) :
    (send R f).map g = send T f := by
  classical
  exact Matrix.ext fun _ _ ↦ by
    rw [Matrix.map_apply, send_apply, send_apply, apply_ite g, map_one, map_zero]

theorem read_map [Semiring T] (f : U → V) (g : R →+* T) :
    (read R f).map g = read T f := by
  classical
  exact Matrix.ext fun _ _ ↦ by
    rw [Matrix.map_apply, read_apply, read_apply, apply_ite g, map_one, map_zero]

variable [Fintype V]

theorem mul_send (A : Matrix S V R) (f : U → V) :
    A * send R f = A.submatrix id f := by
  classical
  exact Matrix.ext fun _ _ ↦ by simp [Matrix.mul_apply, send_apply]

theorem read_mul (f : U → V) (A : Matrix V S R) :
    read R f * A = A.submatrix f id := by
  classical
  exact Matrix.ext fun _ _ ↦ by simp [Matrix.mul_apply, read_apply]

theorem read_send [DecidableEq U] {f : U → V} (hf : Function.Injective f) :
    read R f * send R f = 1 := by
  classical
  rw [mul_send]
  exact Matrix.ext fun _ _ ↦ by simp [read_apply, Matrix.one_apply, hf.eq_iff]

end

variable (R) [Fintype U] [Fintype V] [SeminormedRing R] [NormOneClass R]

theorem norm_send {f : U → V} (hf : Function.Injective f) : ‖send R f‖ ≤ 1 := by
  classical
  rw [send_eq]
  exact (Matrix.opNorm_submatrix_le _ _ hf).trans Matrix.opNorm_one_le

theorem norm_read (f : U → V) : ‖read R f‖ ≤ 1 := by
  classical
  rw [read_eq]
  exact (Matrix.opNorm_submatrix_le _ _ Function.injective_id).trans Matrix.opNorm_one_le

end

/-! ## Encoder and decoder -/

variable (n : ℕ)

/-- Degree-axis dilation. -/
def dil (ξ : ℂ) : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i ↦ ξ ^ i.val

def decoder (h : U → ℂ) (ξ : ℂ) : Matrix (Fin n) U ℂ :=
  dil n ξ * (vander n h)ᵀ

def encoder [Fintype S] (h : S → ℂ) (ξ : ℂ) : Matrix S (Fin n) ℂ :=
  (lagrange n h)ᵀ * dil n ξ⁻¹

/-- Encoder deployed on selected starts. -/
def deploy [Fintype S] (start : S → U) (h : U → ℂ) (ξ : ℂ) : Matrix U (Fin n) ℂ :=
  send ℂ start * encoder n (h ∘ start) ξ

theorem decoder_apply (h : U → ℂ) (ξ : ℂ) (i : Fin n) (x) :
    decoder n h ξ i x = (ξ * h x) ^ i.val := by
  rw [decoder, dil, Matrix.diagonal_mul, Matrix.transpose_apply, vander_apply, mul_pow]

theorem norm_dil {ξ : ℂ} (hξ : ‖ξ‖ = 1) : ‖dil n ξ‖ ≤ 1 := by
  rw [dil, Matrix.linfty_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by simp [hξ]

theorem norm_decoder [Fintype U] (h : U → ℂ) {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    ‖decoder n h ξ‖ ≤ ‖(vander n h)ᵀ‖ :=
  (Matrix.linfty_opNorm_mul ..).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_dil n hξ))

theorem dil_mul_inv {ξ : ℂ} (hξ : ξ ≠ 0) : dil n ξ * dil n ξ⁻¹ = 1 := by
  simp only [dil, Matrix.diagonal_mul_diagonal, ← mul_pow, mul_inv_cancel₀ hξ, one_pow]
  exact Matrix.diagonal_one

theorem decoder_send [Fintype V] (h : V → ℂ) (ξ : ℂ) (f : S → V) :
    decoder n h ξ * send ℂ f = decoder n (h ∘ f) ξ := by
  rw [mul_send]
  exact Matrix.ext fun _ _ ↦ by simp [decoder_apply]

theorem decoder_shift {h h' : S → ℂ} {g : ℂ} (hg : ∀ x, h' x = h x + g) (ξ : ℂ) :
    decoder n h' ξ = (translateMat n n (ξ * g))ᵀ * decoder n h ξ := by
  have h0 (z : ℂ) (i) : z ^ i = pascal z 0 i := by simp [pascal]
  apply Matrix.ext
  intro i x
  rw [decoder_apply, hg, mul_add, h0, pascal_add, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Matrix.transpose_apply, translateMat_eq_pascal, decoder_apply, h0, mul_comm]

variable [Fintype S]

theorem norm_encoder (h : S → ℂ) {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    ‖encoder n h ξ‖ ≤ ‖(lagrange n h)ᵀ‖ :=
  (Matrix.linfty_opNorm_mul ..).trans (mul_le_of_le_one_right (norm_nonneg _)
    (norm_dil n (by simp [hξ])))

theorem norm_deploy [Fintype U] {start : S → U} (hs : Function.Injective start)
    (h : U → ℂ) {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    ‖deploy n start h ξ‖ ≤ ‖(lagrange n (h ∘ start))ᵀ‖ :=
  (Matrix.linfty_opNorm_mul ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_send ℂ hs)).trans (norm_encoder n _ hξ))

variable {n} {ξ : ℂ}

theorem inverse (hn : n ≤ Fintype.card S) {h : S → ℂ} (hh : Function.Injective h)
    (hξ : ξ ≠ 0) : decoder n h ξ * encoder n h ξ = 1 := by
  rw [decoder, encoder, Matrix.mul_assoc, ← Matrix.mul_assoc (vander n h)ᵀ,
    ← Matrix.transpose_mul, lagrange_mul_vander_of_le hn hh, Matrix.transpose_one,
    Matrix.one_mul, dil_mul_inv n hξ]

theorem via_send [Fintype V] (hn : n ≤ Fintype.card S)
    {h : S → ℂ} (hh : Function.Injective h)
    {h' : V → ℂ} {dest : S → V} {g : ℂ} (hg : ∀ x, h' (dest x) = h x + g)
    (hξ : ξ ≠ 0) :
    decoder n h' ξ * send ℂ dest * encoder n h ξ = (translateMat n n (ξ * g))ᵀ := by
  rw [decoder_send, decoder_shift n (h' := h' ∘ dest) hg, Matrix.mul_assoc, inverse hn hh hξ,
    Matrix.mul_one]

/-- Encoder/decoder identity when `A` moves start basis columns to the
destination basis. It suffices to check that its restriction
`A * send ℂ start` is the function matrix of `dest`. -/
theorem via_move [Fintype U] [Fintype V] (hn : n ≤ Fintype.card S)
    {start : S → U} {h : U → ℂ} (hh : Function.Injective (h ∘ start))
    {A : Matrix V U ℂ} {dest : S → V} (hA : A * send ℂ start = send ℂ dest)
    {h' : V → ℂ} {g : ℂ} (hg : ∀ x, h' (dest x) = h (start x) + g)
    (hξ : ξ ≠ 0) :
    decoder n h' ξ * A * deploy n start h ξ = (translateMat n n (ξ * g))ᵀ := by
  rw [deploy, ← Matrix.mul_assoc, Matrix.mul_assoc _ A, hA]
  exact via_send hn hh hg hξ

end OAI.NumberTheory.Transcendence.CurvePeriods.Moment

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Amp
section

/-!
# Amplification deck

Amplify fault suppression at high (paper 6 §i17). We use many
tracks (through-wires), but we share the same head (payload and
buffer) for all of them. A summand of the bridge protocol has one
active track; its exchange uses *only* the head and this track, besides
the clocks. Its postprocessing can use all the tracks.

Here we work without the clocks.

* Moment code on all tracks at once.
* Operators on the deck = head × all tracks.
* Given a faulty swap matrix and a desired deck operator, express
  this operator, up to a remainder of high order in the faults, by a
  sum, over active tracks, of
  (swap) × (postprocessing) × (faulty swap).
  If the desired operator acts by specified moves on the tracks,
  the postprocessing obeys those moves on the **position** for the
  active track (so here it is the payload that moves).
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

open Pace Seed Moment
open scoped Matrix Matrix.Norms.Operator Kronecker

/-! ## The through-wires -/

def spare (L : ℕ) : ℕ := (2 ^ (L ^ 2)) ^ 30

def copies (L : ℕ) : ℕ := spare L + 1

abbrev Rep (L : ℕ) := Fin (copies L)

variable {L : ℕ}

namespace Tiles
variable (t : Tiles)

abbrev Tracks (L : ℕ) := Rep L → t.Track
abbrev Origins (L : ℕ) := Rep L → t.D × t.Start

abbrev wire (L : ℕ) := Fintype.card (t.Origins L)
abbrev Code (L : ℕ) := Fin (t.wire L)
abbrev Rest (L : ℕ) := Fin (spare L) → t.Track
abbrev Deck (p : Pace L) := t.Head p × t.Tracks L

abbrev bundle (p : Pace L) [NeZero (M p)] : Bundle where
  A := t.Head p
  W := t.Code L

def Ride (u : t.Start → t.P) (x' x : t.Pos) : Prop :=
  ∃ a d, x = (t.start a, d) ∧ x' = (u a, d)

def Scored (u : t.Start → t.P) : Prop :=
  ∃ c : ℂ, ∀ a, t.score (u a) = t.score (t.start a) + c

theorem scored_start : t.Scored t.start :=
  ⟨0, by simp⟩

def dest (u : t.Start → t.P) (x : t.Origins L) : t.Tracks L :=
  fun j ↦ ((x j).1, u (x j).2)

def motion (L : ℕ) (u : t.Start → t.P) : Matrix (t.Tracks L) (t.Tracks L) ℂ :=
  send ℂ (t.dest u) * read ℂ (t.dest t.start)

theorem route_motion (u : t.Start → t.P) (j : Rep L) :
    Routed (fun v' v ↦ t.Ride u (v' j).swap (v j).swap) (t.motion L u) := by
  intro v' v h
  rw [motion, Matrix.mul_apply] at h
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [send_apply, read_apply] at hx
  split_ifs at hx <;> simp at hx
  subst v' v
  exact ⟨(x j).2, (x j).1, rfl, rfl⟩

section
variable {t} {u : t.Start → t.P}

theorem Scored.injective (h : t.Scored u) : Function.Injective u := by
  obtain ⟨c, hc⟩ := h
  exact fun a b hab ↦ t.inj
    (add_right_cancel ((hc a).symm.trans ((congrArg _ hab).trans (hc b))))

theorem Scored.dest (h : t.Scored u) : Function.Injective (t.dest (L := L) u) := by
  intro x y hxy
  funext j
  have h1 := congrArg Prod.fst (congrFun hxy j)
  have h2 := congrArg Prod.snd (congrFun hxy j)
  exact Prod.ext h1 (h.injective h2)

theorem Scored.norm_motion (h : t.Scored u) : ‖t.motion L u‖ ≤ 1 :=
  (Matrix.linfty_opNorm_mul ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_send ℂ h.dest)).trans (norm_read ..))

end

private theorem project_inj {S V : Type} [Finite S] [AddCommGroup V] [Module ℂ V]
    {v : S → V} (hv : Function.Injective v) :
    ∃ f : Module.Dual ℂ V, Function.Injective (f ∘ v) := by
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ)
    (fun x : {x : S × S // x.1 ≠ x.2} ↦ v x.val.1 - v x.val.2)
    (fun x ↦ sub_ne_zero.mpr (hv.ne x.property))
  refine ⟨f, fun a b hab ↦ by_contra fun h ↦ hf ⟨(a,b), h⟩ ?_⟩
  rw [map_sub]
  exact sub_eq_zero.mpr hab

/-- Combining track scores, including the inert coarse labels in the score. -/
structure Score (L : ℕ) where
  value : t.Tracks L → ℂ
  inj : Function.Injective (value ∘ t.dest t.start)
  ride {u} : t.Scored u → ∃ c : ℂ, ∀ x, value (t.dest u x) = value (t.dest t.start x) + c

instance score_nonempty (L : ℕ) : Nonempty (t.Score L) := by
  let θ : t.D ↪ ℂ :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.valEmbedding.trans (Infinite.natEmbedding ℂ))
  let v (w : t.Tracks L) (j : Rep L) := (θ (w j).1, t.score (w j).2)
  have hv : Function.Injective (v ∘ t.dest t.start) := by
    intro x y h
    funext j
    have h1 := congrArg Prod.fst (congrFun h j)
    have h2 := congrArg Prod.snd (congrFun h j)
    exact Prod.ext (θ.injective h1) (t.inj h2)
  obtain ⟨f, hf⟩ := project_inj hv
  refine ⟨f ∘ v, hf, ?_⟩
  rintro u ⟨c, hc⟩
  refine ⟨f (fun _ ↦ (0, c)), fun x ↦ ?_⟩
  rw [Function.comp_apply, Function.comp_apply, ← map_add]
  exact congrArg f (funext fun j ↦ Prod.ext (add_zero _).symm (hc (x j).2))

def meter (L : ℕ) : t.Score L := Classical.ofNonempty

def sendCode (L : ℕ) (ξ : ℂ) : Matrix (t.Tracks L) (t.Code L) ℂ :=
  deploy _ (t.dest t.start) (t.meter L).value ξ

def readCode (L : ℕ) (ξ : ℂ) : Matrix (t.Code L) (t.Tracks L) ℂ :=
  decoder _ (t.meter L).value ξ

theorem code_light (L : ℕ) :
    ∀ᶠ p in fast L, ∀ ξ : ℂ, ‖ξ‖ = 1 →
      ‖t.sendCode L ξ‖ ≤ Real.exp p.light ∧ ‖t.readCode L ξ‖ ≤ Real.exp p.light := by
  refine Filter.Eventually.mp (Filter.Eventually.and (Sublight.const _).bound_one
    (Sublight.const _).bound_one) (Filter.Eventually.of_forall fun p h ξ hξ ↦
      ⟨(norm_deploy _ t.scored_start.dest _ hξ).trans h.1, (norm_decoder _ _ hξ).trans h.2⟩)

def stepCode (L : ℕ) (u : t.Start → t.P) : ℂ :=
  let x : t.Origins L := Classical.ofNonempty
  (t.meter L).value (t.dest u x) - (t.meter L).value (t.dest t.start x)

theorem Scored.code {t : Tiles} {u : t.Start → t.P} (h : t.Scored u) (L : ℕ)
    {ξ : ℂ} (hξ : ξ ≠ 0) :
    t.readCode L ξ * t.motion L u * t.sendCode L ξ =
      (translateMat _ _ (ξ * t.stepCode L u))ᵀ := by
  classical
  apply via_move le_rfl (t.meter L).inj (dest := t.dest u) _ _ hξ
  · rw [motion, Matrix.mul_assoc, read_send t.scored_start.dest, Matrix.mul_one]
  · obtain ⟨c, hc⟩ := (t.meter L).ride h
    have : t.stepCode L u = c := sub_eq_iff_eq_add'.mpr (hc _)
    rw [this]; exact hc

/-! ## The active track -/

def expose (j : Rep L) : t.Tracks L ≃ t.Track × t.Rest L :=
  (Fin.insertNthEquiv (n := spare L) (fun _ ↦ t.Track) j).symm

theorem active (j : Rep L) (v : t.Tracks L) : (t.expose j v).1 = v j := rfl

variable (p : Pace L) (j : Rep L)

def layer : t.Deck p ≃ t.Slot p × t.Rest L :=
  ((Equiv.refl _).prodCongr (t.expose j)).trans (Equiv.prodAssoc ..).symm

variable {p}

def whereAt (x : t.Deck p) : t.Pos :=
  (x.1.1, (x.2 j).1)

def cargo (x : t.Deck p) : t.Pos :=
  (x.2 j).swap

/-- Operate on the head and active track; tensor identity on resting
tracks. -/
def put {R : Type} [Semiring R] (X : Matrix (t.Slot p) (t.Slot p) R) :
    Matrix (t.Deck p) (t.Deck p) R :=
  (X ⊗ₖ (1 : Matrix (t.Rest L) (t.Rest L) R)).submatrix (t.layer p j) (t.layer p j)

def spin (t : Tiles) (p : Pace L) (j : Rep L) (R : Type) [Semiring R] :
    Matrix (t.Deck p) (t.Deck p) R :=
  t.put j (t.swapMat p R)

section
variable {R S : Type} [CommSemiring R]

theorem put_apply (X : Matrix (t.Slot p) (t.Slot p) R) (x y) :
    t.put j X x y =
      if (t.layer p j x).2 = (t.layer p j y).2 then X (t.layer p j x).1 (t.layer p j y).1 else 0 := by
  simp [put, Matrix.one_apply]

theorem put_map [CommSemiring S] (X : Matrix (t.Slot p) (t.Slot p) R) (f : R →+* S) :
    (t.put j X).map f = t.put j (X.map f) :=
  Matrix.ext fun x y ↦ by simp [put_apply, apply_ite f]

theorem spin_map [CommSemiring S] (f : R →+* S) :
    (t.spin p j R).map f = t.spin p j S := by
  have h : (t.swapMat p R).map f = t.swapMat p S :=
    Matrix.ext fun x y ↦ by simp [swapMat_apply, apply_ite f]
  rw [spin, put_map, h, spin]

theorem spin_spin : t.spin p j R * t.spin p j R = 1 := by
  have h : t.swapMat p R * t.swapMat p R = 1 := by
    refine Matrix.ext fun x y ↦ ?_
    have he : t.swap p (t.swap p y) = y := rfl
    simp [Matrix.mul_apply, swapMat_apply, Matrix.one_apply, he]
  rw [spin, put, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, h, Matrix.one_mul,
      Matrix.one_kronecker_one]
  exact Matrix.submatrix_one _ (t.layer p j).injective

theorem still (X : Matrix (t.Slot p) (t.Slot p) R) {i : Rep L} (h : i ≠ j) :
    Routed (fun x y ↦ t.cargo i x = t.cargo i y) (t.put j X) := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (n := spare L) h
  intro x y hxy
  rw [put_apply] at hxy
  split at hxy
  · rename_i he
    exact congrArg Prod.swap (congrFun he k)
  contradiction

theorem turns :
    Routed (fun x y ↦ t.whereAt j x = t.cargo j y ∧ t.cargo j x = t.whereAt j y)
      (t.spin p j R) := by
  intro x y hxy
  rw [spin, put_apply, swapMat_apply] at hxy
  split_ifs at hxy <;> try contradiction
  rename_i he
  exact ⟨congrArg t.pos he, congrArg (fun z ↦ z.2.swap) he⟩

end

section
variable {R : Type} [SeminormedCommRing R] [NormOneClass R]

theorem norm_put (X : Matrix (t.Slot p) (t.Slot p) R) :
    ‖t.put j X‖ ≤ ‖X‖ := by
  rw [put, Matrix.opNorm_submatrix_equiv]
  exact (Matrix.opNorm_kronecker_le ..).trans
    (mul_le_of_le_one_right (norm_nonneg _) Matrix.opNorm_one_le)

theorem norm_spin : ‖t.spin p j R‖ ≤ 1 :=
  (t.norm_put ..).trans
    ((Matrix.opNorm_submatrix_le _ _ (t.swap p).injective).trans Matrix.opNorm_one_le)

end

/-! ## Telescope -/

variable (X : Matrix (t.Slot p) (t.Slot p) ℂ)

def loss : Matrix (t.Deck p) (t.Deck p) ℂ :=
  1 - t.spin p j ℂ * t.put j X

theorem loss_still {i : Rep L} (h : i ≠ j) :
    Routed (fun x y ↦ t.cargo i x = t.cargo i y) (t.loss j X) := by
  rw [loss, sub_eq_add_neg, ← neg_one_smul ℂ]
  exact Routed.add (Routed.one fun _ ↦ rfl)
    (((t.still j _ h).mul (t.still j _ h) (fun _ _ _ ↦ Eq.trans)).smul _)

theorem norm_loss :
    ‖t.loss j X‖ ≤ ‖X - t.swapMat p ℂ‖ := by
  have h : t.spin p j ℂ - t.put j X = t.put j (t.swapMat p ℂ - X) := by
    refine Matrix.ext fun x y ↦ ?_
    rw [Matrix.sub_apply, spin, put_apply, put_apply, put_apply]
    split <;> simp
  rw [loss, ← t.spin_spin (p := p) j, ← Matrix.mul_sub, h]
  exact (Matrix.linfty_opNorm_mul ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (t.norm_spin j)).trans
      ((t.norm_put ..).trans_eq (norm_sub_rev ..)))

variable (Q : Matrix (t.Deck p) (t.Deck p) ℂ)

/-- Remainder after paying for all active tracks below the index. -/
def remnant : Fin (copies L + 1) → Matrix (t.Deck p) (t.Deck p) ℂ :=
  Fin.induction Q (fun i F ↦ F * t.loss i X)

def post : Matrix (t.Deck p) (t.Deck p) ℂ :=
  t.spin p j ℂ * t.remnant X Q j.castSucc * t.spin p j ℂ

def earned : Matrix (t.Deck p) (t.Deck p) ℂ :=
  t.spin p j ℂ * (t.post j X Q * t.put j X)

theorem remnant_zero : t.remnant X Q 0 = Q := Fin.induction_zero ..

theorem remnant_succ :
    t.remnant X Q j.succ = t.remnant X Q j.castSucc * t.loss j X :=
  Fin.induction_succ ..

theorem earned_eq :
    t.earned j X Q = t.remnant X Q j.castSucc - t.remnant X Q j.succ := by
  rw [remnant_succ, loss, Matrix.mul_sub, Matrix.mul_one, sub_sub_cancel,
    earned, post]
  simp only [← Matrix.mul_assoc, spin_spin, Matrix.one_mul]

theorem telescope :
    ∑ j, t.earned j X Q = Q - t.remnant X Q (Fin.last _) := by
  have e := (Fin.sum_univ_castSucc (t.remnant X Q)).symm.trans (Fin.sum_univ_succ _)
  rw [remnant_zero] at e
  simp only [earned_eq, Finset.sum_sub_distrib]
  rw [sub_eq_sub_iff_add_eq_add]
  exact e

/-- Routed postprocessing. -/
theorem post_route (r : t.Pos → t.Pos → Prop)
    (h : Routed (fun x y ↦ r (t.cargo j x) (t.cargo j y)) Q) :
    Routed (fun x y ↦ r (t.whereAt j x) (t.whereAt j y)) (t.post j X Q) := by
  have hr (k) (hk : k ≤ j.castSucc) :
      Routed (fun x y ↦ r (t.cargo j x) (t.cargo j y)) (t.remnant X Q k) := by
    induction k using Fin.induction with
    | zero => rw [remnant_zero]; exact h
    | succ i ih =>
      have hij : i < j := hk
      rw [remnant_succ]
      exact (ih hij.le).mul (t.loss_still _ X hij.ne') (fun _ _ _ h₁ h₂ ↦ h₂ ▸ h₁)
  have hl : Routed (fun x y ↦ r (t.whereAt j x) (t.cargo j y))
      (t.spin p j ℂ * t.remnant X Q j.castSucc) :=
    (t.turns j).mul (hr _ le_rfl) (fun _ _ _ h₁ h₂ ↦ h₁.1 ▸ h₂)
  exact hl.mul (t.turns j) (fun _ _ _ h₁ h₂ ↦ h₂.2 ▸ h₁)

section
variable {X Q}

theorem norm_remnant {ε : ℝ} (hX : ‖X - t.swapMat p ℂ‖ ≤ ε) (hQ : ‖Q‖ ≤ 1)
    (k : Fin (copies L + 1)) :
    ‖t.remnant X Q k‖ ≤ ε ^ k.val := by
  induction k using Fin.induction with
  | zero => rw [remnant_zero, Fin.val_zero, pow_zero]; exact hQ
  | succ i ih =>
    rw [remnant_succ, Fin.val_succ, pow_succ]
    exact (Matrix.linfty_opNorm_mul ..).trans
      (mul_le_mul ih ((t.norm_loss ..).trans hX) (norm_nonneg _) ((norm_nonneg _).trans ih))

theorem norm_post (hX : ‖X - t.swapMat p ℂ‖ ≤ 1) (hQ : ‖Q‖ ≤ 1) :
    ‖t.post j X Q‖ ≤ 1 :=
  (Matrix.linfty_opNorm_mul ..).trans ((mul_le_of_le_one_left (norm_nonneg _) ((Matrix.linfty_opNorm_mul ..).trans ((mul_le_of_le_one_left (norm_nonneg _) (t.norm_spin j)).trans ((t.norm_remnant hX hQ _).trans_eq (one_pow _))))).trans (t.norm_spin j))

end

/-! ## Targeting a matrix unit while moving all tracks -/

variable (u : t.Start → t.P) (f : t.Head p × t.Head p)

def unitMat : Matrix (t.Head p) (t.Head p) ℂ := Matrix.single f.2 f.1 1

def order : Matrix (t.Deck p) (t.Deck p) ℂ := t.unitMat f ⊗ₖ t.motion L u

theorem norm_unitMat : ‖t.unitMat f‖ ≤ 1 := by
  rw [Matrix.opNorm_le_iff zero_le_one]
  intro i
  by_cases h : f.2 = i
  · simp [unitMat, Matrix.single, h, apply_ite (‖·‖)]
  · simp [unitMat, Matrix.single, h]

variable {u} in
theorem norm_order (h : t.Scored u) : ‖t.order u f‖ ≤ 1 :=
  (Matrix.opNorm_kronecker_le ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (t.norm_unitMat _)).trans h.norm_motion)

theorem post_ride :
    Routed (fun x y ↦ t.Ride u (t.whereAt j x) (t.whereAt j y))
      (t.post j X (t.order u f)) := by
  apply post_route
  intro x y h
  exact t.route_motion u j (right_ne_zero_of_mul h)

end Tiles
end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Game
section

/-!
# Bridge protocol and its high and low readings

We now combine amplification, exchange, and local clock transitions.

A script calls an exchange gate once in each summand (active track).
After this call, the script follows up with a toll and a joint-clock
operation; movement on the deck in this follow-up must respect
prescribed position moves. A scripted run can be taken over any
polynomial coefficient ring.

Here we describe complex scripts reproducing the desired high-side
deformation up to an amplified fault remnant (when using the high
model of exchange). We also show how any suitably behaved script
composes with a regular low model of exchange for recovery via
the next scalar register.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

open Pace Seed MvPolynomial Tiles
open scoped Matrix Kronecker

variable {L : ℕ} {t : Tiles} {p : Pace L} {Y n : Type} [Fintype Y] [DecidableEq Y]
variable [Fintype n] {e : n ↪ Lane L} {s : ℕ} {hi : Matrix n n ℂ}

/-! ## Script -/

section
variable (t p Y)

abbrev Front := K₀ p Y × (t.Head p × t.Code L)
abbrev Rear := K₁ p Y × (t.Head p × t.Code L)
abbrev Fore := K₀ p Y × t.Deck p
abbrev Aft := K₁ p Y × t.Deck p
abbrev Call (s : ℕ) := Key p s × (SlowOps p Y × t.Head p × t.Head p)

abbrev Format (s : ℕ) [NeZero (M p)] : Shape :=
  stockShape p s Y (t.bundle p)

/-- Knobs for scripting a run over an arbitrary ring. -/
structure Script (s : ℕ) (P : Type) where
  /-- From the through-wire label, feed tracks. -/
  send : Matrix (t.Tracks L) (t.Code L) P
  /-- Recover that label from tracks. -/
  read : Matrix (t.Code L) (t.Tracks L) P
  /-- Clock operation before entering the exchange. -/
  pre : t.Pos → Matrix (K₀ p Y) (K₀ p Y) P
  /-- Clock operation on exit. -/
  exit : t.Pos → Matrix (K₁ p Y) (K₁ p Y) P
  /-- Movement after exchange. -/
  follow : Rep L → Call t p Y s → Matrix (t.Deck p) (t.Deck p) P
  /-- After follow-up movement, bend the clocks according to
  the destination position and the call. -/
  act : Call t p Y s → t.Pos → Matrix (K₁ p Y) (K₀ p Y) P

end

section
variable {P U V : Type}

variable (p)

def localAt [Zero P] (j : Rep L) (A : t.Pos → Matrix U V P) :
    Matrix (U × (t.Deck p)) (V × (t.Deck p)) P :=
  Matrix.blockDiagonal (fun x ↦ A (t.whereAt j x))

theorem localAt_mul [Semiring P] {V' : Type} [Fintype V] (j : Rep L)
    (A : t.Pos → Matrix U V P) (B : t.Pos → Matrix V V' P) :
    localAt p j A * localAt p j B = localAt p j (fun x ↦ A x * B x) :=
  (Matrix.blockDiagonal_mul ..).symm

theorem localAt_one [Semiring P] [DecidableEq U] (j : Rep L) :
    localAt p j (fun _ : t.Pos ↦ (1 : Matrix U U P)) = 1 :=
  Matrix.blockDiagonal_one

end

section
variable {P : Type} [CommSemiring P] (j : Rep L)

def activeSplit : (Fore t p Y) ≃ (t.GateIdx p Y) × t.Rest L :=
  ((Equiv.refl _).prodCongr (t.layer p j)).trans (Equiv.prodAssoc ..).symm

/-- Play a gate on the active track. -/
def play (A : Matrix (t.GateIdx p Y) (t.GateIdx p Y) P) : Matrix (Fore t p Y) (Fore t p Y) P :=
  (A ⊗ₖ (1 : Matrix (t.Rest L) (t.Rest L) P)).submatrix (activeSplit j) (activeSplit j)

omit [Fintype Y] [DecidableEq Y] in
theorem play_add (A B : Matrix (t.GateIdx p Y) (t.GateIdx p Y) P) :
    play j (A + B) = play j A + play j B := by
  rw [play, Matrix.add_kronecker]; rfl

omit [Fintype Y] [DecidableEq Y] in
theorem play_apply (A : Matrix (t.GateIdx p Y) (t.GateIdx p Y) P) (x y) :
    play j A x y = if (activeSplit j x).2 = (activeSplit j y).2 then
      A (activeSplit j x).1 (activeSplit j y).1 else 0 := by
  simp [play, Matrix.one_apply]

omit [Fintype Y] [DecidableEq Y] in
theorem play_cut (A : Matrix (t.GateIdx p Y) (t.GateIdx p Y) P) (x y) :
    cut (play j A) x y = if (t.layer p j x).2 = (t.layer p j y).2 then
      cut A (t.layer p j x).1 (t.layer p j y).1 else 0 := by
  apply Matrix.ext
  intro k l
  rw [cut_apply, play_apply]
  change (if (t.layer p j x).2 = (t.layer p j y).2 then _ else _) = _
  split <;> rfl

omit [Fintype Y] in
theorem play_put (X : Matrix (t.Slot p) (t.Slot p) P) :
    play (Y := Y) j ((1 : Matrix (K₀ p Y) (K₀ p Y) P) ⊗ₖ X) =
      (1 : Matrix (K₀ p Y) (K₀ p Y) P) ⊗ₖ t.put j X := by
  apply Matrix.ext
  rintro ⟨k,x⟩ ⟨l,y⟩
  rw [play_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply, put_apply]
  change (if (t.layer p j x).2 = (t.layer p j y).2 then _ else _) = _
  split
  · rfl
  · rw [mul_zero]

end

section
variable {R : Type} [CommRing R]

def twist (t : Tiles) (p : Pace L) (Y : Type) [Fintype Y] [DecidableEq Y]
    (j : Rep L) (P : Type) [Semiring P] : Matrix (Aft t p Y) (Aft t p Y) P :=
  1 ⊗ₖ t.spin p j P

namespace Script
variable (S : Script t p Y s (MvPolynomial (Vars L) R))

def feed : Matrix (Fore t p Y) (Front t p Y) (MvPolynomial (Vars L) R) :=
  (1 : Matrix _ _ (MvPolynomial (Vars L) R)) ⊗ₖ ((1 : Matrix _ _ (MvPolynomial (Vars L) R)) ⊗ₖ S.send)

def drain : Matrix (Rear t p Y) (Aft t p Y) (MvPolynomial (Vars L) R) :=
  (1 : Matrix _ _ (MvPolynomial (Vars L) R)) ⊗ₖ ((1 : Matrix _ _ (MvPolynomial (Vars L) R)) ⊗ₖ S.read)

def finish (j : Rep L) : Matrix (Rear t p Y) (Aft t p Y) (MvPolynomial (Vars L) R) :=
  S.drain * twist t p Y j (MvPolynomial (Vars L) R) * localAt p j S.exit

def step (e : n ↪ Lane L) (j : Rep L) (b : (Call t p Y s)) : Matrix (Aft t p Y) (Fore t p Y) (MvPolynomial (Vars L) R) :=
  localAt p j (S.act b) * (toll R p Y e (offsets b.1) ⊗ₖ S.follow j b)

/-- A single term (one choice of the active track). -/
def playOne (e : n ↪ Lane L) (A : Matrix (t.GateIdx p Y) (t.GateIdx p Y) (MvPolynomial (Vars L) R)) (j : Rep L) (b : (Call t p Y s)) :
    Matrix (Rear t p Y) (Front t p Y) (MvPolynomial (Vars L) R) :=
  S.finish j * (S.step e j b * play j A) * localAt p j S.pre * S.feed

/-- The sum of terms. -/
def playAll (e : n ↪ Lane L) (A : Matrix (t.GateIdx p Y) (t.GateIdx p Y) (MvPolynomial (Vars L) R)) (b : (Call t p Y s)) :=
  ∑ j, S.playOne e A j b

theorem playOne_add (e : n ↪ Lane L) (A B : Matrix (t.GateIdx p Y) (t.GateIdx p Y) (MvPolynomial (Vars L) R)) (j : Rep L) (b : (Call t p Y s)) :
    S.playOne e (A + B) j b = S.playOne e A j b + S.playOne e B j b := by
  simp only [playOne, play_add, Matrix.mul_add, Matrix.add_mul]

end Script
end

section
variable [NeZero (M p)]

def front (a : ((Format t p Y s)).A) (w : ((Format t p Y s)).W) : Front t p Y :=
  (pack₀ a.1 a.2.1, a.2.2, w.2)

def rear (c : ((Format t p Y s)).C) : Rear t p Y :=
  (pack₁ c.1 c.2.1, c.2.2)

/-- From all-call responses to an outer tensor. -/
def exportTensor {P : Type} (F : (Call t p Y s) → Matrix (Rear t p Y) (Front t p Y) P) (x : ((Format t p Y s)).Idx) : P :=
  F x.2.2.1 (rear x.2.2.2) (front x.2.1 x.1)

end

/-! ## Going into the gauge frames -/

theorem play_gauged (j : Rep L) (G : t.Pos → StageGauge L Y)
    (F : Matrix (t.GateIdx p Y) (t.GateIdx p Y) (Poly L)) :
    play j (gauged t p G F) =
      localAt p j (fun x ↦ (G x).g (aMask p Y)) * play j F * localAt p j (fun x ↦ (G x).back (aMask p Y)) := by
  apply cut_ext
  intro x y
  rw [localAt, localAt, cut_mul_diag, cut_diag_mul, play_cut, play_cut]
  split
  · rw [gauged, cut_mul_diag, cut_diag_mul]
    rfl
  · rw [Matrix.mul_zero, Matrix.zero_mul]

namespace Script
variable (S : Script t p Y s (Poly L))

section
variable (G : t.Pos → StageGauge L Y)

/-- Modified input operation (enters the gauge frame). -/
def loadAt (x : t.Pos) : Matrix (K₀ p Y) (K₀ p Y) (Poly L) :=
  (G x).back (aMask p Y) * S.pre x

/-- Modified finishing operations (from the frame). -/
def unload (j : Rep L) : Matrix (Rear t p Y) (Aft t p Y) (Poly L) :=
  S.finish j * localAt p j (fun x ↦ (G x).g (cMask p Y))

/-- Step seen between frames. -/
def between (e : n ↪ Lane L) (j : Rep L) (b : (Call t p Y s)) : Matrix (Aft t p Y) (Fore t p Y) (Poly L) :=
  localAt p j (fun x ↦ (G x).back (cMask p Y)) * S.step e j b * localAt p j (fun x ↦ (G x).g (aMask p Y))

theorem gauged_one (F : Matrix (t.GateIdx p Y) (t.GateIdx p Y) (Poly L)) (e : n ↪ Lane L) (j : Rep L) (b : (Call t p Y s)) :
    S.playOne e (gauged t p G F) j b =
      S.unload G j * (S.between G e j b * play j F) * localAt p j (S.loadAt G) * S.feed := by
  rw [playOne, play_gauged, unload, between]
  unfold loadAt
  rw [← localAt_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (localAt _ _ (fun x ↦ (G x).g (cMask p Y))), localAt_mul]
  simp only [Clock.Gauge.g_back, localAt_one, Matrix.one_mul]

theorem between_cut (e : n ↪ Lane L) (j : Rep L) (b : (Call t p Y s)) (x y : (t.Deck p)) :
    cut (S.between G e j b) x y =
      S.follow j b x y • cross e (offsets b.1) (S.act b (t.whereAt j x))
        (G (t.whereAt j x)) (G (t.whereAt j y)) := by
  unfold between step localAt
  rw [cut_mul_diag, cut_diag_mul, cut_diag_mul, cut_kronecker, cross,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc]

end

end Script

namespace Exchange

variable (E : Exchange t p Y e s hi)

/-- Move chosen by the call. -/
def ride (b : (Call t p Y s)) : t.Start → t.P :=
  E.move (jump e (offsets b.1))

def route (j : Rep L) (b : (Call t p Y s)) (x y : (t.Deck p)) : Prop :=
  t.Ride (E.ride b) (t.whereAt j x) (t.whereAt j y)

theorem scored (b : (Call t p Y s)) : t.Scored (E.ride b) :=
  E.score_move _

end Exchange

namespace Script

open Clock

structure Legal (S : Script t p Y s (Poly L)) (E : Exchange t p Y e s hi) : Prop where
  filtered (b x) : Filtered (fee p s) (S.act b x)
  routed (j b) : Routed (E.route j b) (S.follow j b)

theorem Legal.covered (h : Room p s) {S : Script t p Y s (Poly L)}
    {E : Exchange t p Y e s hi} (hS : S.Legal E)
    {T : Matrix n n ℂ} {G : t.Pos → StageGauge L Y} {F : Matrix (t.GateIdx p Y) (t.GateIdx p Y) (Poly L)}
    (hG : ∀ z a d, ∃ z' : Jump L (s+1) n,
      Displaces t p G (t.start a, d) (E.move z a, d) e T z')
    (hF : ∀ i j, Filtered (added p) (cut F i j))
    (j : Rep L) (b : (Call t p Y s)) (x y : (t.Deck p)) :
    Covered e T (s+1) (cut (S.between G e j b * play j F) x y) := by
  rw [cut_mul]
  refine .sum fun v _ ↦ ?_
  rw [between_cut, Matrix.smul_mul]
  by_cases hz : S.follow j b x v = 0
  · rw [hz, zero_smul]; exact .zero
  apply Covered.smul
  apply h.low_cross _ (hS.filtered ..)
  · rw [play_cut]; split
    · exact hF ..
    · exact .zero
  · obtain ⟨a, d, hv, hx⟩ := hS.routed j b hz
    rw [hv, hx]
    exact hG _ a d

end Script

/-! ## High script -/

namespace Exchange

variable (E : Exchange t p Y e s hi)

def order (b : (Call t p Y s)) := t.order (E.ride b) b.2.2

def perfect := ideal t p E.G E.X

variable (h : Room p s) (ξ : ℂ)

/-- The high script. -/
def blueprint (E : Exchange t p Y e s hi) (h : Room p s) (ξ : ℂ) :
    Script t p Y s (Poly L) where
  send := (t.sendCode L ξ).map C
  read := (t.readCode L ξ).map C
  pre x := (E.G x).g (aMask p Y)
  exit x := (E.G x).back (cMask p Y)
  follow j b := (t.post j E.X (E.order b)).map C
  act b x := h.coat b.1 b.2.1 (E.G x)

theorem legal : (E.blueprint h ξ).Legal E where
  filtered _ _ := h.filtered_coat ..
  routed _ _ := (t.post_ride ..).map C (map_zero _)

theorem load (x : t.Pos) : (E.blueprint h ξ).loadAt E.G x = 1 :=
  (E.G x).back_g _

theorem unload (j : Rep L) :
    (E.blueprint h ξ).unload E.G j =
      (E.blueprint h ξ).drain * twist t p Y j (Poly L) := by
  rw [Script.unload, Script.finish, Matrix.mul_assoc, localAt_mul]
  have hg : (fun x ↦ (E.blueprint h ξ).exit x * (E.G x).g (cMask p Y)) = fun _ ↦ 1 :=
    funext fun x ↦ (E.G x).back_g _
  rw [hg, localAt_one, Matrix.mul_one]

theorem between (j : Rep L) (b : (Call t p Y s)) :
    (E.blueprint h ξ).between E.G e j b =
      h.swing e hi b.1 b.2.1 ⊗ₖ (E.blueprint h ξ).follow j b := by
  apply cut_ext
  intro x y
  rw [Script.between_cut, cut_kronecker]
  by_cases hz : (E.blueprint h ξ).follow j b x y = 0
  · rw [hz, zero_smul, zero_smul]
  refine congrArg (_ • ·) (h.high_cross b.2.1 ?_)
  obtain ⟨a, d, hy, hx⟩ := (E.legal h ξ).routed j b hz
  rw [hy, hx]
  exact E.displaces _ a d

/-- Target response with any deck operator. -/
def response (E : Exchange t p Y e s hi) (h : Room p s) (ξ : ℂ) (b : (Call t p Y s)) :
    Matrix (t.Deck p) (t.Deck p) ℂ →+ Matrix (Rear t p Y) (Front t p Y) (Poly L) where
  toFun Q := (E.blueprint h ξ).drain * (h.swing e hi b.1 b.2.1 ⊗ₖ Q.map (C (σ := Vars L))) *
    (E.blueprint h ξ).feed
  map_zero' := by simp
  map_add' Q Q' := by simp [Matrix.map_add _ (map_add _), Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul]

theorem perfect_one (j : Rep L) (b : (Call t p Y s)) :
    (E.blueprint h ξ).playOne e E.perfect j b =
      E.response h ξ b (t.earned j E.X (E.order b)) := by
  rw [perfect, ideal, Script.gauged_one, funext (E.load h ξ), localAt_one, Matrix.mul_one,
    unload, between, play_put, twist, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.mul_assoc (E.blueprint h ξ).drain, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [response, AddMonoidHom.coe_mk, ZeroHom.coe_mk, earned, Matrix.map_mul, Matrix.map_mul,
    spin_map, put_map]
  rfl

theorem perfect_all (b : (Call t p Y s)) :
    (E.blueprint h ξ).playAll e E.perfect b - E.response h ξ b (E.order b) =
      -E.response h ξ b (t.remnant E.X (E.order b) (Fin.last _)) := by
  simp only [Script.playAll, perfect_one, ← map_sum, telescope, map_sub]
  abel

variable {ξ}

theorem order_response (hξ : ξ ≠ 0) (b : (Call t p Y s)) :
    E.response h ξ b (E.order b) =
      h.swing e hi b.1 b.2.1 ⊗ₖ
        (t.unitMat b.2.2 ⊗ₖ (translateMat (t.wire L) (t.wire L)
          (ξ * t.stepCode L (E.ride b)))ᵀ).map (C (σ := Vars L)) := by
  rw [response, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Script.drain, Script.feed,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    order, Tiles.order, mapMat_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, ← (E.scored b).code _ hξ, mapMat_kronecker,
    Matrix.map_mul, Matrix.map_mul]
  rfl

variable [NeZero (M p)]

/-- The high deformation. -/
def path (E : Exchange t p Y e s hi) (h : Room p s)
    (x : (Format t p Y s).Idx) : Polynomial (Poly L) :=
  let b := x.2.2.1
  let i := front x.2.1 x.1
  let k := rear x.2.2.2
  Polynomial.C (h.swing e hi b.1 b.2.1 k.1 i.1) *
    (Polynomial.C (C (t.unitMat b.2.2 k.2.1 i.2.1)) *
      pascal (Polynomial.X * Polynomial.C (C (t.stepCode L (E.ride b)))) i.2.2.val k.2.2.val)

private theorem eval_pascal (x : Polynomial (Poly L)) (j k) (y) :
    (pascal x j k).eval y = pascal (x.eval y) j k :=
  map_pascal (Polynomial.evalRingHom y) x j k

theorem path_order (hξ : ξ ≠ 0) (x) :
    (E.path h x).eval (C ξ) = exportTensor (fun b ↦ E.response h ξ b (E.order b)) x := by
  rw [exportTensor, E.order_response h hξ]
  simp only [path, Polynomial.eval_mul, eval_pascal, Polynomial.eval_C, Polynomial.eval_X,
    Matrix.kroneckerMap_apply, Matrix.map_apply, Matrix.transpose_apply,
    translateMat_eq_pascal, map_mul, map_pascal]

theorem path_zero (x) :
    (E.path h x).eval 0 = pump e (fun _ ↦ hi) (stock p s Y (t.bundle p) x) := by
  simp only [path, Polynomial.eval_mul, Polynomial.eval_C, eval_pascal, Polynomial.eval_X,
    zero_mul, pascal_zero, front, rear, h.high, stock, Shape.tmul, map_mul,
    Function.comp_apply, pump_C, Bundle.tensor]
  rw [mul_assoc, Bundle.map_tensorOver]
  refine congrArg₂ (· * ·) rfl ?_
  simp only [Bundle.tensorOver, Shape.split, Equiv.coe_fn_mk, unitMat, Matrix.single,
    Matrix.of_apply, apply_ite C, map_one, map_zero, ← Fin.ext_iff]
  simp only [ite_mul, one_mul, zero_mul]
  simp only [mul_ite, mul_one, mul_zero, ← ite_and]
  simp only [and_assoc, and_comm, eq_comm]

end Exchange
end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

end
end
end
