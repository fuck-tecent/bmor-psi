import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.IrreducibleDef
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part013Grid
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part024RectField
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part034Game
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part045Exact
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part053CoeffsSubring
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part059Carry
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part060Orbit
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part069Connectivity

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.MixedTate.LoopD.Rep
section

/-!
# The contragredient affine representation

We use the contragredient of `AGL.sym`: a module of polynomials.
There is a linear-invariant reading (constant term) which after translations
probes all coordinates.

After substituting many copies of the original space, this representation can
test arbitrary polynomial relations in a linear automorphism's entries. See
`rho`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.LoopD

open Matrix Groups PolyAction

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {R S : Type*} [CommRing R] [CommRing S] (d : ℕ)

/-- Representation of affine transformations on polynomial coefficients. -/
def rep : AGL ι R →* GL (Mon ι d) R :=
  glDual.comp (AGL.sym d)

/-- Restrict to linear transformations. -/
def lin : GL ι R →* GL (Mon ι d) R :=
  (rep d).comp AGL.linear

/-- Restrict further to a product of copies of the same transformation. -/
def rho : GL ι R →* GL (Mon (ι × ι) d) R :=
  (lin d).comp (glCopies ι)

lemma lin_eq (g : GL ι R) : lin d g = rep d (AGL.linear g) := rfl

lemma rho_eq (g : GL ι R) : rho d g = lin d (glCopies ι g) := rfl

lemma val_rep (g : AGL ι R) :
    (rep d g).val = (AGL.sym d g⁻¹).valᵀ := by
  rw [map_inv]; rfl

lemma val_lin (g : GL ι R) :
    (lin d g).val = (affMat d g⁻¹.val 0)ᵀ := by
  rw [lin_eq, val_rep, ← map_inv]
  rfl

lemma val_rho (g : GL ι R) :
    (rho d g).val = (affMat d (glCopies ι g⁻¹).val 0)ᵀ := by
  rw [rho_eq, val_lin, map_inv]

lemma map_rep (σ : R →+* S) (g : AGL ι R) :
    GeneralLinearGroup.map σ (rep d g) = rep d (AGL.map σ g) := by
  simp only [rep, MonoidHom.comp_apply, map_glDual, AGL.map_sym]

lemma map_lin (σ : R →+* S) (g : GL ι R) :
    GeneralLinearGroup.map σ (lin d g) = lin d (GeneralLinearGroup.map σ g) := by
  rw [lin_eq, lin_eq, map_rep, AGL.map_linear]

lemma map_rho (σ : R →+* S) (g : GL ι R) :
    GeneralLinearGroup.map σ (rho d g) = rho d (GeneralLinearGroup.map σ g) := by
  rw [rho_eq, rho_eq, map_lin, map_glCopies]

omit [Fintype ι] in
lemma evalVec_zero :
    evalVec d (0 : ι → R) = Pi.single 0 1 := by
  funext m
  by_cases h : m = 0
  · simp [h]
  have hm : m.val.degree ≠ 0 := fun e => h (Mon.ext ((Finsupp.degree_eq_zero_iff _).mp e))
  rw [Pi.single_apply, ite_eq_right h]
  simpa only [zero_smul, zero_pow hm, zero_mul] using evalVec_smul (0 : R) 0 m

lemma rep_read (g : AGL ι R) :
    (rep d g).val 0 = evalVec d g⁻¹.offset := by
  rw [val_rep]
  have h := AGL.sym_mulVec_evalVec d g⁻¹ 0
  rw [evalVec_zero, mulVec_single_one, AGL.act_zero] at h
  exact h

lemma rep_shift_read (x : ι → R) :
    (rep d (AGL.shift (-x))).val 0 = evalVec d x := by
  rw [rep_read, AGL.shift_neg, inv_inv, AGL.offset_shift]

lemma lin_reader (g : GL ι R) (v : Mon ι d → R) :
    ((lin d g).val *ᵥ v) 0 = v 0 := by
  change (rep d (AGL.linear g)).val 0 ⬝ᵥ v = _
  rw [rep_read, ← map_inv, AGL.offset_linear, evalVec_zero, single_dotProduct, one_mul]

open MvPolynomial (bind₁)

/-- Action is pullback by the inverse. -/
lemma rep_mulVec_coeffVec (g : AGL ι R) {p : MvPolynomial ι R}
    (hp : p.totalDegree ≤ d) :
    (rep d g).val *ᵥ coeffVec d p =
      coeffVec d (bind₁ (affine g⁻¹.lin.val g⁻¹.offset) p) := by
  rw [val_rep, AGL.val_sym, mulVec_transpose, coeffVec_bind₁_affine _ _ hp]

lemma rho_mulVec_coeffVec (g : GL ι R) {p : MvPolynomial (ι × ι) R}
    (hp : p.totalDegree ≤ d) :
    (rho d g).val *ᵥ coeffVec d p =
      coeffVec d (bind₁ (affine (glCopies ι g⁻¹).val 0) p) := by
  rw [val_rho, mulVec_transpose, coeffVec_bind₁_affine _ _ hp]

end OAI.NumberTheory.Transcendence.LoopD

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.LoopD.Lower
section

/-! # Reading test and lower bound -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.LoopD

open Arith MixedTate.Kalman Matrix
open Real (exp)

variable {b : Type} [Fintype b]

/-- Basic test data: the common hypotheses in rigidity and amplification arguments. -/
structure Admissible (s : ℕ) (K : IntermediateField ℚ ℂ)
    (B : ℝ) (f : b → qbar) (e : b → ℤ) : Prop where
  dim_le : Fintype.card b ^ 2 ≤ s
  field_le : Module.finrank ℚ K ≤ 2 ^ s
  height_ge : 1 ≤ B
  defined_over (i : b) : (f i : ℂ) ∈ K
  height_le : affineHeight f ≤ B
  impulse_le (i : b) : ‖e i‖ ≤ 2 ^ s

variable [DecidableEq b]

def reading (P : GL b ℂ) (f : b → qbar) (e : b → ℤ) : ℂ :=
  (fun i => (f i : ℂ)) ⬝ᵥ (P.val *ᵥ (fun i => (e i : ℂ)))

/-- A nonvanishing reading is not tinier than the precision. -/
def Lower (s : ℕ) (K : IntermediateField ℚ ℂ) (P : GL b ℂ) (B : ℝ) : Prop :=
  ∀ f e, Admissible s K B f e → reading P f e ≠ 0 →
    exp (-(precision s * B)) < ‖reading P f e‖

variable {s : ℕ} {K : IntermediateField ℚ ℂ}
variable {P : GL b ℂ} {B : ℝ} {f : b → qbar} {e : b → ℤ}

theorem admissible_of_test {p : Nat.Primes} {v : b → ℤ}
    (t : Test s p K P B f e v) : Admissible s K B f e :=
  { t with }

omit [DecidableEq b] in
theorem Admissible.mono (a : Admissible s K B f e)
    {B' : ℝ} (h : B ≤ B') : Admissible s K B' f e :=
  { a with
    height_ge := a.height_ge.trans h
    height_le := a.height_le.trans h }

/-- It suffices to exclude borderline examples at every height budget. -/
theorem lower_of_ne
    (ne : ∀ B' ≥ B, ∀ f e, Admissible s K B' f e →
      ‖reading P f e‖ ≠ exp (-(precision s * B'))) :
    Lower s K P B := by
  intro f e a h
  by_contra! hle
  have hx : 0 < ‖reading P f e‖ := norm_pos_iff.mpr h
  have hp : 0 < precision s := by rw [precision_def]; positivity
  let B' := -Real.log ‖reading P f e‖ / precision s
  have hb : B ≤ B' := by
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm]
    simpa only [neg_neg] using neg_le_neg ((Real.log_le_iff_le_exp hx).mpr hle)
  apply ne B' hb f e (a.mono hb)
  rw [mul_comm]
  unfold B'
  rw [div_mul_cancel₀ _ hp.ne', neg_neg, Real.exp_log hx]

end OAI.NumberTheory.Transcendence.LoopD

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.LoopD.Drive
section

/-! # Drive rigidity: outputs for the orbit and measure arguments -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.LoopD

open Drive MixedTate.Kalman

/-- Qualitative regime: for fixed degree test and prime, the rigidity test
holds (at all large scales and then all large height budgets). -/
def DRigid : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
    (ι : Type) [DecidableEq ι] [Fintype ι] (V : Vertex K ι),
    V.Ready False → Continuous V.gal →
    ∀ (d : ℕ) (p : Nat.Primes),
      ∀ᶠ s in Filter.atTop, ∀ᶠ B in Filter.atTop,
        Rigid s p K (rho d V.P) ((rho d).comp (V.galMod (level s p))) B

/-- Lower bounds at all large height budgets. If `Q`, the regime is
quantitative: there is no initial height threshold. The scale threshold
is polynomial in degree. -/
def DAmp : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
    (ι : Type) [DecidableEq ι] [Fintype ι] (V : Vertex K ι)
    (Q : Prop), V.Ready Q → Continuous V.gal →
    ∃ c : ℕ, ∀ d s : ℕ, (d+2)^c ≤ s →
      ∃ B₀ : ℝ, 1 ≤ B₀ ∧ (Q → B₀ = 1) ∧
      ∀ B ≥ B₀, ∀ (L : IntermediateField ℚ ℂ) [NumberField L],
        K ≤ L → Lower s L (rho d V.P) B

end OAI.NumberTheory.Transcendence.LoopD

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.LoopD.World
section

/-!
# Label game via mobile sensor: statements

We state the two laws deduced from the `MobilePrinciple` and
`AmpPrinciple` respectively. The first is for qualitative rigidity
(and feeds into P5), while the second is for quantitation.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.LoopD

open Arith Mobile MixedTate.Kalman Matrix
open Real (exp)

/-- Budget of smaller-order logarithmic errors (e.g. dimension costs). -/
def overhead (s : ℕ) (B : ℝ) : ℝ := exp ((s:ℝ)^25000) * B

theorem overhead_def (s : ℕ) (B : ℝ) : overhead s B = exp ((s:ℝ)^25000) * B := rfl

abbrev cfg (s : ℕ) (p : Nat.Primes) (B : ℝ) : Config where
  s
  k := alphabet s
  n := level s p
  ℓ := overhead s B

lemma cfg_s (s p B) : (cfg s p B).s = s := rfl
lemma cfg_k (s p B) : (cfg s p B).k = alphabet s := rfl
lemma cfg_n (s p B) : (cfg s p B).n = level s p := rfl
lemma cfg_ell (s p B) : (cfg s p B).ℓ = overhead s B := rfl

/-- Move height ceiling. -/
def hcap (s : ℕ) (B : ℝ) : ℝ := precision s * B / exp ((s:ℝ)^90)

theorem hcap_def (s : ℕ) (B : ℝ) : hcap s B = precision s * B / exp ((s:ℝ)^90) := rfl

/-- World conditions at which we can apply both laws. -/
structure WorldInputs {s p B}
    {K : IntermediateField ℚ ℂ}
    {b : Type} [Fintype b] [DecidableEq b]
    {J : Type} [Fintype J] [DecidableEq J]
    (w : World b (cfg s p B) J) (gal : GK K →* GL b (ZMod (level s p))) : Prop where
  card_le : (Fintype.card J : ℝ) ≤ exp (overhead s B)
  valid : w.Valid
  capped : w.H ≤ hcap s B
  localizes : w.Localizes
  remarks : ∀ σ : GK K, w.Remarks σ (gal σ)

/-- If a world has good behavior, there is a label game obstruction. -/
def WorldLaw : Prop :=
  ∀ᶠ s in Filter.atTop,
  ∀ (p : Nat.Primes) (B : ℝ) (K : IntermediateField ℚ ℂ) [NumberField K]
    (b : Type) [Fintype b] [DecidableEq b]
    (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    (w : World b (cfg s p B) J)
    (gal : GK K →* GL b (ZMod (level s p))),
    WorldInputs w gal → w.Good → Obstacle s p K (w.P false) gal B

/-- Large frame budget (amplification only). -/
def ampFrame (s : ℕ) : ℝ := (s:ℝ)^12000

theorem ampFrame_def (s : ℕ) : ampFrame s = (s:ℝ)^12000 := rfl

/-- Allows grid separation even a bit below requested precision! -/
def ampU (s : ℕ) (B : ℝ) : ℝ := 2 * (precision s * B)

/-- A world good for amplification excludes borderline readings.
Combined with `lower_of_ne` and worlds at variable height scales,
this leads to actual lower bounds on nonvanishing readings. -/
def AmpLaw : Prop :=
  ∀ᶠ s in Filter.atTop,
  ∀ (p : Nat.Primes) (B : ℝ) (K : IntermediateField ℚ ℂ) [NumberField K]
    (b : Type) [Fintype b] [DecidableEq b]
    (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    (w : World b (cfg s p B) J)
    (gal : GK K →* GL b (ZMod (level s p))),
    p.val ≤ s → Continuous gal →
    WorldInputs w gal → w.GoodAmp (ampFrame s) (ampU s B) →
    ∀ f e, Admissible s K B f e →
      ‖reading (w.P false) f e‖ ≠ exp (-(precision s * B))

end OAI.NumberTheory.Transcendence.LoopD

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.LoopD.WorldProof
section

/-!
# World rigidity: interpreting the label game

The `MobilePrinciple` (respectively `AmpPrinciple`) is violated if we can find
samples that are simultaneously good and collapsing.

* Choose the `graph` samples, allowing **all** de Rham inputs annihilated
  by the test functional. Good sample behavior now just needs many distinct
  readings from a short set of lift vectors; the graph lemma lets us
  coordinate these into a high-dimensional grid.
* A winning strategy collapses the samples via tiny shifts. After a Galois
  action and return to the reference marking the de Rham inputs are still
  in the same kernel (coefficients fixed). Thus to make the shift of
  labels by a multiple of the impulse, we just need to correct back into
  that kernel after the compensating change to the de Rham vectors. This
  is a high-precision correction because reading the impulse gives almost
  zero!
* Ordinary test: multiples of the transverse vector give the distinct readings.
* Amplification test: use multiples of the impulse itself. The small
  separation is adequate here, and now a winning strategy *always* exists
  by the control law. This is what forbids readings of the borderline size.

All dependencies on numerical scale inequalities are isolated in
`WorldScales`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.LoopD

open Arith Mobile MixedTate.Kalman Matrix
open Real (exp log)

/-- Minor bit budget covering functional coefficients. -/
def bits (s : ℕ) (B : ℝ) : ℝ := 2 ^ s * B

structure WorldBounds (s : ℕ) (p : Nat.Primes) (B : ℝ)
    (b : Type) [Fintype b] : Prop where
  valid : (cfg s p B).Valid b
  validAmp : (cfg s p B).ValidAmp (ampFrame s) (ampU s B)
  cap_margin : exp ((s:ℝ)^40) * (cfg s p B).goodPrec ≤ hcap s B
  log_alphabet : log (alphabet s) ≤ exp s
  log_level : log (level s p) ≤ exp s
  fixed_lift : (2:ℝ)^s * (alphabet s:ℝ)^100 ≤ level s p
  ell : 10 * bits s B + log (level s p) ≤ overhead s B
  ample : overhead s B ≤ precision s * B
  plane : (lastWidth s:ℝ) ≤ (cfg s p B).planeCount
  tiny : (primary s p:ℝ) * 2^s / level s p ≤ (cfg s p B).tiny
  step : (cfg s p B).stepPrec (hcap s B) + bits s B ≤ precision s * B
  grid : ((cfg s p B).D b : ℝ) ≤ (alphabet s:ℝ)^100
  ampLift : ((cfg s p B).D b : ℝ) * 2^s / level s p ≤ exp (-100 * ampFrame s)

def WorldScales : Prop :=
  ∀ᶠ s in Filter.atTop,
    ∀ (p : Nat.Primes), p.val ≤ s →
    ∀ B : ℝ, 1 ≤ B →
    ∀ (b : Type) [Fintype b] [Nonempty b], Fintype.card b ≤ s →
      WorldBounds s p B b

end OAI.NumberTheory.Transcendence.LoopD

end
end

noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

open Arith
open Real (exp log)

/-! ## Charging samples -/

/-- Base the charge function on local heights of a tuple plus a fixed
archimedean margin. -/
theorem Charge.of_tuple_arch {ι : Type*} [Finite ι] (x : ι → qbar)
    {H C : ℝ} (hC : 0 ≤ C) (hH : affineHeight x + C ≤ H)
    {Bound : Emb qbar → ℝ → Prop}
    (h : ∀ (v : Emb qbar) (r : ℝ), 0 ≤ r →
      (∀ i, ‖v.cHom (x i)‖ ≤ exp r) → Bound v (r + v.arch C)) :
    Charge H Bound := by
  have hx := Set.finite_range x
  refine ⟨fun v => v.logsAff x + v.arch C,
    (Emb.light_logsAff hx).add (Emb.light_arch C),
    fun v => add_nonneg (v.logsAff_nonneg hx) (v.arch_nonneg hC), ?_, ?_⟩
  · rwa [Emb.mean_add, Emb.mean_logsAff hx, Emb.mean_arch]
  intro v
  exact h v _ (v.logsAff_nonneg hx)
    (fun i => (v.norm_cHom _).le.trans (v.abv_le_exp_logsAff hx i))

theorem Charge.of_tuple {ι : Type*} [Finite ι] (x : ι → qbar)
    {H : ℝ} (hH : affineHeight x ≤ H)
    {Bound : Emb qbar → ℝ → Prop}
    (h : ∀ (v : Emb qbar) (r : ℝ), 0 ≤ r →
      (∀ i, ‖v.cHom (x i)‖ ≤ exp r) → Bound v r) :
    Charge H Bound := by
  apply Charge.of_tuple_arch x (le_refl 0) (by simpa using hH)
  intro v r hr hx
  simpa using h v r hr hx

variable {τ b : Type} [Fintype τ] [Fintype b]
    {c : Config} {F : Matrix τ b qbar} {l : Labels b c}

theorem family_valid_tuple {ι : Type} [Finite ι] (x : ι → qbar)
    (idx : τ → b → ι) (hF : ∀ i j, F i j = x (idx i j))
    (h : affineHeight x + log (Fintype.card τ) + log (Fintype.card b) + 1 ≤ c.ℓ) :
    (family c F l).Valid := by
  have hC : 0 ≤ log (Fintype.card τ) + log (Fintype.card b) + 1 := add_nonneg (add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))
      zero_le_one
  apply Charge.of_tuple_arch x hC (by simpa only [← add_assoc] using h)
  intro v r _ hx u hu s j
  have hF' : ∀ i j, ‖v.cHom (F i j)‖ ≤ exp r := by
    simpa only [hF] using fun i j => hx (idx i j)
  by_cases hv : v.base = none
  · simpa only [Emb.arch, ite_eq_left hv, ← add_assoc] using family_bound v.cHom hF' hu s j
  · have := completedAt.isUltrametricDist hv
    simpa only [Emb.arch, ite_eq_right hv, add_zero] using family_bound_ultra v.cHom hF' hu s j

theorem family_valid
    (h : affineHeight (fun i : τ × b => F i.1 i.2)
      + log (Fintype.card τ) + log (Fintype.card b) + 1 ≤ c.ℓ) :
    (family c F l).Valid :=
  family_valid_tuple _ Prod.mk (fun _ _ => rfl) h

theorem graph_valid {f : b → qbar}
    (h : affineHeight f + log (Fintype.card b) + 1 ≤ c.ℓ) :
    (graph c f l).Valid := by
  apply family_valid_tuple f (fun _ j => j) (fun _ _ => rfl)
  simpa using h

end OAI.NumberTheory.Transcendence.Mobile

namespace OAI.NumberTheory.Transcendence.LoopD

open Arith Mobile MixedTate.Kalman Matrix
open Real (exp log)

variable {s : ℕ} {p : Nat.Primes} {B : ℝ} {b : Type}

lemma le_bits (s : ℕ) (hB : 1 ≤ B) : B ≤ bits s B :=
  le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))

lemma s_le_bits (s : ℕ) (hB : 1 ≤ B) : (s:ℝ) ≤ bits s B := by
  have h : (s:ℝ) ≤ 2 ^ s := by exact_mod_cast (Nat.lt_two_pow_self (n := s)).le
  exact h.trans (le_mul_of_one_le_right (by positivity) hB)

lemma log_card_le [Fintype b] (h : Fintype.card b ≤ s)
    (hpos : 0 < Fintype.card b) : log (Fintype.card b) ≤ s :=
  (Real.log_le_self (by positivity)).trans (Nat.cast_le.mpr h)

lemma WorldBounds.ten [Fintype b] (h : WorldBounds s p B b) :
    10 * bits s B ≤ (cfg s p B).ℓ := by
  have : 1 ≤ (level s p : ℝ) := by exact_mod_cast NeZero.one_le
  exact (le_add_of_nonneg_right (Real.log_nonneg this)).trans h.ell

lemma mass_degree {d : ℕ} (hd : 0 < d) (hds : d ≤ 2^s) :
    (cfg s p B).mass ≤ (d : ℝ)⁻¹ := by
  change exp (-((s:ℝ)^2)) ≤ _
  rw [Real.exp_neg]
  apply inv_anti₀ (by positivity)
  calc
    (d:ℝ) ≤ 2 ^ s := by exact_mod_cast hds
    _ ≤ exp 1 ^ s := by
      gcongr
      linarith only [Real.add_one_le_exp 1]
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, mul_one, Real.exp_le_exp]
      exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) s

lemma primary_le : primary s p ≤ level s p :=
  Nat.le_of_dvd (NeZero.pos _) (primary_dvd_level s p)

section Multiples

/-- Ordinary integer numerator lift. -/
def multiple (t : ℕ) (v : b → ℤ) : b → ℤ :=
  fun i => t * v i

lemma reduce_multiple (n t : ℕ) (v : b → ℤ) :
    reduce n (multiple t v) = fun i => t * (v i : ZMod n) := by
  funext i
  simp only [reduce, multiple, Int.cast_mul, Int.cast_natCast]

lemma norm_frac_multiple (n t : ℕ) (v : b → ℤ) (i : b) :
    ‖frac n (multiple t v) i‖ = t * ‖v i‖ / n := by
  simp [frac, multiple, Int.norm_eq_abs]

variable [Fintype b] [DecidableEq b]
    (P : GL b ℂ) (f : b → qbar) (v : b → ℤ)

lemma read_frac (n t : ℕ) :
    (refHom ∘ f) ⬝ᵥ (P.val *ᵥ frac n (multiple t v)) =
      (t / (n : ℂ)) * reading P f v := by
  have hf : frac n (multiple t v) = (t / (n : ℂ)) • (fun i => (v i : ℂ)) := by
    funext i
    simp only [frac, multiple, Int.cast_mul, Int.cast_natCast,
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [hf, mulVec_smul, dotProduct_smul]
  rfl

lemma separation {n : ℕ} [NeZero n] {j k : ℕ} (h : j ≠ k) {a q : ℝ}
    (ha : a + log n ≤ q)
    (hr : exp q ≤ ‖reading P f v‖) :
    exp a ≤
      ‖(refHom ∘ f) ⬝ᵥ (P.val *ᵥ frac n (multiple j v)) -
       (refHom ∘ f) ⬝ᵥ (P.val *ᵥ frac n (multiple k v))‖ := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [read_frac, read_frac, ← sub_mul, ← sub_div, div_mul_eq_mul_div,
    norm_div, norm_mul, Complex.norm_natCast]
  apply (le_div_iff₀ hn).mpr
  have h1 := Real.exp_le_exp.mpr ha
  rw [Real.exp_add, Real.exp_log hn] at h1
  refine h1.trans (hr.trans (le_mul_of_one_le_left (norm_nonneg _) ?_))
  have hd : 1 ≤ |(j : ℤ) - k| := by rw [le_abs]; omega
  rw [← Complex.ofReal_natCast j, ← Complex.ofReal_natCast k,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact_mod_cast hd

end Multiples

/-! ## Tiny shifts -/

variable [Fintype b] [DecidableEq b]
    {P : GL b ℂ} {f : b → qbar} {e : b → ℤ}

lemma WorldBounds.graph_tiny (h : WorldBounds s p B b)
    {H : ℝ} (hH : H ≤ hcap s B)
    {σ : GQ} (hσ : conjHom σ ∘ f = refHom ∘ f)
    {i : b} (hi : exp (-(bits s B)) ≤ ‖(refHom ∘ f) i‖)
    (he : ∀ i, ‖e i‖ ≤ 2 ^ s)
    (htiny : ‖reading P f e‖ ≤ exp (-(precision s * B)))
    {g : GL b (ZMod ((cfg s p B)).n)}
    {l l' : Labels b (cfg s p B)}
    (t : Sample b (cfg s p B) → ℕ) (ht : ∀ a, t a ≤ primary s p)
    (ht' : ∀ a, g.val *ᵥ l a + reduce ((cfg s p B)).n (multiple (t a) e) = l' a) :
    Tiny (graph (cfg s p B) f l) (graph (cfg s p B) f l') P H σ g := by
  have hin : (refHom ∘ f) i ≠ 0 := norm_pos_iff.mp ((Real.exp_pos _).trans_le hi)
  have hf : f ≠ 0 := Function.ne_iff.mpr ⟨i, (map_ne_zero refHom).mp hin⟩
  intro u _
  let desired (a : Sample b (cfg s p B)) :=
    (graph (cfg s p B) f l).atPlace (conjHom σ) u a - P.val *ᵥ frac ((cfg s p B)).n (multiple (t a) e)
  choose v hv _ hnorm using fun a => correct (desired a) hin
  obtain ⟨u', hu'⟩ := graph_surj refHom l' hf hv
  refine ⟨u', fun a => multiple (t a) e, ht', ?_, ?_⟩
  · intro a j
    rw [norm_frac_multiple]
    apply le_trans _ h.tiny
    rw [cfg_n]
    gcongr
    · exact ht a
    · exact he j
  intro a j
  rw [hu']
  apply (hnorm a j).trans
  have hz := graph_dot (conjHom σ) u a
  rw [hσ] at hz
  unfold desired
  rw [dotProduct_sub, hz, zero_sub, read_frac,
      norm_div, norm_neg, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have hn : 0 < (((cfg s p B)).n : ℝ) := Nat.cast_pos.mpr (NeZero.pos (level s p))
  have ht1 : (t a : ℝ) / ((cfg s p B)).n ≤ 1 :=
    (div_le_one hn).mpr (Nat.cast_le.mpr ((ht a).trans primary_le))
  calc
    _ ≤ (1 * exp (-(precision s * B))) / exp (-(bits s B)) := by gcongr
    _ ≤ _ := by
      rw [one_mul, ← Real.exp_sub, Real.exp_le_exp]
      have hstep : ((cfg s p B)).stepPrec H ≤ ((cfg s p B)).stepPrec (hcap s B) := by
        unfold Config.stepPrec
        gcongr
      linarith only [hstep, h.step]

/-! ## Applying the test data -/

lemma functional_ne {q : ℝ} (h : exp q ≤ ‖reading P f e‖) : f ≠ 0 := by
  intro hf
  have : reading P f e = 0 := by simp [reading, hf, dotProduct]
  rw [this, norm_zero] at h
  exact (Real.exp_pos q).not_ge h

variable {K : IntermediateField ℚ ℂ}

section
omit [DecidableEq b]

lemma Admissible.dim (a : Admissible s K B f e) : Fintype.card b ≤ s :=
  (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans a.dim_le

lemma Admissible.conj (a : Admissible s K B f e) {σ : GQ} (h : σ ∈ GK K) :
    conjHom σ ∘ f = refHom ∘ f := by
  funext i
  exact congrArg refHom ((mem_GK K).mp h _ (a.defined_over i))

lemma Admissible.valid (a : Admissible s K B f e) (h : WorldBounds s p B b)
    (l : Labels b (cfg s p B)) : (graph (cfg s p B) f l).Valid :=
  graph_valid (by
    linarith only [le_bits s a.height_ge, s_le_bits s a.height_ge, h.ten,
      a.height_ge, a.height_le, log_card_le a.dim h.valid.b_pos])

end
variable [NumberField K]

section
omit [DecidableEq b]

lemma Admissible.joint (a : Admissible s K B f e) :
    jointDegree f * affineHeight f ≤ bits s B := by
  have h : jointDegree f ≤ 2 ^ s := by
    rw [← jointDegree_map refHom f]
    exact (jointDegree_le_of_mem K a.defined_over).trans a.field_le
  exact mul_le_mul (by exact_mod_cast h) a.height_le (affineHeight_nonneg _) (by positivity)

lemma Admissible.norm_le (a : Admissible s K B f e) (i : b) :
    ‖refHom (f i)‖ ≤ exp (bits s B) :=
  (Emb.abv_le_affineHeight ⟨none, refHom⟩ (Set.finite_range f) i).trans
    (Real.exp_le_exp.mpr a.joint)

end

/-! ## Grids -/

lemma Admissible.grid (a : Admissible s K B f e) (h : WorldBounds s p B b)
    (hP : GLBound (bits s B) P) {r U q : ℝ}
    (hr : r ≤ bits s B)
    (hq : (bits s B - U) + log (level s p) ≤ q)
    {v : b → ℤ}
    (hlift : ∀ i, ((cfg s p B)).D b * ‖v i‖ / level s p ≤ exp r)
    (hread : exp q ≤ ‖reading P f v‖)
    {W : Set (b → ZMod (level s p))}
    (hW : ∀ t : ℕ, (fun i => t * (v i : ZMod (level s p))) ∈ W) :
    ∃ l : Labels b (cfg s p B), (∀ x, l x ∈ W) ∧ (graph (cfg s p B) f l).GridAligned P r U := by
  obtain ⟨l, hm, hg⟩ := exists_good_graph hr
    (a.height_ge.trans (le_bits s a.height_ge))
    ((log_card_le a.dim h.valid.b_pos).trans (s_le_bits s a.height_ge))
    h.ten hP (functional_ne hread) a.norm_le (fun j => multiple j.val v)
    (fun j i => by
      rw [norm_frac_multiple]
      apply le_trans _ (hlift i)
      rw [cfg_n]
      gcongr
      exact j.isLt.le)
    (fun _ _ hj => separation _ _ _ (Fin.val_ne_of_ne hj) hq hread)
  refine ⟨l, fun x => ?_, hg⟩
  obtain ⟨j, hj⟩ := hm x
  rw [hj, reduce_multiple]
  exact hW _

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
lemma ordinary_grid {v : b → ℤ} (test : Test s p K P B f e v)
    (h : WorldBounds s p B b) (hP : GLBound (bits s B) P)
    {W : Set (b → ZMod (level s p))}
    (hW : ∀ t : ℕ, (fun i => t * (v i : ZMod (level s p))) ∈ W) :
    ∃ l : Labels b (cfg s p B), (∀ x, l x ∈ W) ∧ (graph (cfg s p B) f l).Good P := by
  obtain ⟨l, hm, hg⟩ := (admissible_of_test test).grid h hP
    (s_le_bits s test.height_ge) (U := ((cfg s p B)).ℓ) (q := -B) (by
      rw [cfg_ell]
      linarith only [le_bits s test.height_ge, test.height_ge, h.ell])
    (fun i => by
      have hn := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos (level s p))
      apply le_trans _ (Real.one_le_exp (by positivity))
      rw [div_le_one hn, mul_comm]
      exact (mul_le_mul_of_nonneg_left h.grid (norm_nonneg _)).trans (test.lift_le i))
    test.separation hW
  exact ⟨l, hm, hg.good⟩

lemma Admissible.amp_grid (a : Admissible s K B f e)
    (hread : ‖reading P f e‖ = exp (-(precision s * B)))
    (h : WorldBounds s p B b) (hP : GLBound (bits s B) P)
    {W : Set (b → ZMod (level s p))}
    (hW : ∀ t : ℕ, (fun i => t * (e i : ZMod (level s p))) ∈ W) :
    ∃ l : Labels b (cfg s p B), (∀ x, l x ∈ W) ∧
      (graph (cfg s p B) f l).GoodAmp P (ampFrame s) (ampU s B) := by
  change ∃ l : Labels b (cfg s p B), _ ∧
    (graph (cfg s p B) f l).GridAligned P (-100 * ampFrame s) (ampU s B)
  have h0 : 0 ≤ bits s B := le_trans zero_le_one (a.height_ge.trans (le_bits s a.height_ge))
  apply a.grid h hP _ _ _ hread.ge hW
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (le_trans (by positivity) h.validAmp.frame)) h0
  · unfold ampU
    linarith only [h0, h.ample, h.ell]
  · intro i
    apply le_trans _ h.ampLift
    gcongr
    exact a.impulse_le i

/-! ## Terminality and collapse -/

/-- Once there are few distinct labels, terminality follows: after
conjugation, some (possibly conjugated) functional kills the de Rham input. -/
lemma WorldBounds.terminal (h : WorldBounds s p B b)
    (hf : f ≠ 0)
    {W : Set (b → ZMod (level s p))} (hw : W.ncard ≤ lastWidth s)
    {l : Labels b (cfg s p B)} (hm : ∀ a, l a ∈ W)
    (σ : GQ) (g : GL b (ZMod ((cfg s p B)).n)) :
    Terminal (graph (cfg s p B) f l) P σ g := by
  classical
  intro u _
  let normal := conjHom σ ∘ f
  let lift x := Layout.vals (g.val *ᵥ x)
  let response x := normal ⬝ᵥ (P.val *ᵥ frac ((cfg s p B)).n (lift x))
  refine ⟨fun a => lift (l a), normal ᵥ* P.val, W.toFinset.image response,
    fun a => Layout.reduce_vals _,
    fun a => (Layout.vals_bound _).mono (by unfold Config.frameBound; positivity), ?_, ?_, ?_⟩
  · intro h0
    apply postcomp_ne_zero (conjHom σ) hf
    have h1 := congrArg (· ᵥ* P⁻¹.val) h0
    simpa only [vecMul_vecMul, Units.mul_inv, vecMul_one, zero_vecMul] using h1
  · rw [Set.ncard_eq_toFinset_card'] at hw
    exact (Nat.cast_le.mpr (Finset.card_image_le.trans hw)).trans h.plane
  · intro a
    rw [← dotProduct_mulVec, P_sumPoint, dotProduct_add]
    unfold normal
    rw [graph_dot, zero_add]
    exact Finset.mem_image.mpr ⟨l a, Set.mem_toFinset.mpr (hm a), rfl⟩

variable {J : Type} [Fintype J] [DecidableEq J]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
lemma WorldBounds.collapse (h : WorldBounds s p B b)
    {w : World b (cfg s p B) J} {gal : GK K →* GL b (ZMod (level s p))}
    (input : WorldInputs w gal)
    (a : Admissible s K B f e) (hf : f ≠ 0)
    (htiny : ‖reading (w.P false) f e‖ ≤ exp (-(precision s * B)))
    {d : ℕ} {W} (win : Win s p K gal e d W)
    {l : Labels b (cfg s p B)} (hm : ∀ x, l x ∈ W) :
    Collapse w (graph (cfg s p B) f l) d := by
  obtain ⟨i, hne : f i ≠ 0⟩ := Function.ne_iff.mp hf
  have hi : exp (-(bits s B)) ≤ ‖(refHom ∘ f) i‖ :=
    (Real.exp_le_exp.mpr (neg_le_neg a.joint)).trans
      (Emb.le_abv_affineHeight ⟨none, refHom⟩ (Set.finite_range f) hne)
  induction d generalizing W l with
  | zero =>
    rw [Win] at win
    rw [Collapse]
    refine ⟨input.valid, a.valid h _, input.localizes,
      (Often.fixing K).mono (mass_degree Module.finrank_pos a.field_le)
        (fun σ hσ => ⟨_, input.remarks ⟨σ, hσ⟩, h.terminal hf win hm σ _⟩)⟩
  | succ d ih =>
    rw [Win] at win
    rw [Collapse]
    refine ⟨input.valid, a.valid h _, .inl ⟨input.localizes, win.mono le_rfl ?_⟩⟩
    rintro σ ⟨hσ, W', win', hall⟩
    choose t ht ht' using fun x => hall (l x) (hm x)
    let l' : Labels b (cfg s p B) :=
      fun x => (gal ⟨σ, hσ⟩).val *ᵥ l x + reduce ((cfg s p B)).n (multiple (t x) e)
    have hm' (x) : l' x ∈ W' := by simpa only [l', reduce_multiple] using ht' x
    exact ⟨_, _, input.remarks ⟨σ, hσ⟩,
      h.graph_tiny input.capped (a.conj hσ) hi a.impulse_le htiny t ht (fun _ => rfl),
      ih win' hm'⟩

/-! ## World laws -/

lemma depth_le {x : ℝ} (h : x ≤ exp ((s:ℝ)^2)) : x ≤ ((cfg s p B)).maxDepth := by
  change x ≤ exp (2 * (s:ℝ)^2)
  exact h.trans (Real.exp_le_exp.mpr (by linarith only [sq_nonneg (s:ℝ)]))

theorem WorldLaw.assemblyStep (m : MobilePrinciple)
    (scales : WorldScales) : WorldLaw := by
  obtain ⟨S, obstruction⟩ := m
  filter_upwards [scales, Filter.eventually_ge_atTop S] with s scale hs
  intro p B K _ b _ _ J _ _ _ w gal input good f e v test d hd W contain win
  have : Nonempty b := ⟨w.r⟩
  have a := admissible_of_test test
  have h := scale p test.prime_le B a.height_ge b a.dim
  obtain ⟨l, hm, hg⟩ := ordinary_grid test h
    ((input.valid.P_bound false).mono (s_le_bits s a.height_ge)) contain
  exact obstruction b _ hs h.valid J input.card_le w _ good hg d (depth_le hd)
    (h.collapse input a (functional_ne test.separation) test.tiny win hm)

theorem AmpLaw.assemblyStep (m : AmpPrinciple)
    (reach : ReachLaw) (scales : WorldScales) : AmpLaw := by
  obtain ⟨S, obstruction⟩ := m
  filter_upwards [reach, scales, Filter.eventually_ge_atTop S] with s control scale hs
  intro p B K _ b _ _ J _ _ _ w gal hp cont input good f e a heq
  have : Nonempty b := ⟨w.r⟩
  have h := scale p hp B a.height_ge b a.dim
  obtain ⟨d, hd, win⟩ := control p hp K a.field_le b a.dim_le gal cont e
  let W := {x : b → ZMod (level s p) |
    (fun i => project s p (x i)) ∈ reachable s p K gal e}
  obtain ⟨l, hm, hg⟩ := a.amp_grid heq h
    ((input.valid.P_bound false).mono (s_le_bits s a.height_ge)) (W := W)
    (fun t => project_mul_mem self_mem_reachable t)
  exact obstruction b _ hs h.valid _ _ h.validAmp J input.card_le w _ good hg d (depth_le hd)
    (h.collapse input a (functional_ne heq.ge) heq.le win hm)

end OAI.NumberTheory.Transcendence.LoopD

end
end

-- OAI.NumberTheory.Transcendence.Shared.PolyAction.Span
section

/-!
# Spanning by evaluations

Qualitative interpolation: monomial evaluation vectors span their ambient coordinate
space when the field has enough points. More generally the inputs to evaluation
can vary over large subsets and a principal open can be imposed, with a direct bound
on field size (useful over finite fields).

Also, for any nonempty set of points, vanishing there in degree `≤ d` can be tested
on `#(Mon σ d)` points.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

open MvPolynomial

variable {K : Type*} [Field K]

/-- Vanishing on point set proves coefficient vanishing up to degree `d` if and only if
evaluations there span; here is one implication. -/
lemma span_evalVec_of_test {σ : Type*} [Finite σ] (s : Set (σ → K)) (d : ℕ)
    (h : ∀ p : MvPolynomial σ K, p.totalDegree ≤ d → (∀ x ∈ s, eval x p = 0) → p = 0) :
    Submodule.span K (evalVec d '' s) = ⊤ := by
  classical
  by_contra hn
  obtain ⟨f, hf, hmf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (lt_top_iff_ne_top.mpr hn) inferInstance
  obtain ⟨v, rfl⟩ := (dotProductEquiv K (Mon σ d)).surjective f
  have hp := h (fromCoeffs v) (totalDegree_fromCoeffs v) (by
    intro x hx
    rw [eval_fromCoeffs, ← Submodule.mem_bot K, ← hmf]
    exact ⟨evalVec d x, Submodule.subset_span ⟨x, hx, rfl⟩, rfl⟩)
  have hv : v = 0 := by
    rw [← coeffVec_fromCoeffs v, hp, map_zero]
  exact hf (by rw [hv, map_zero])

variable {σ : Type*} [Finite σ] {d : ℕ}

/-- General version of evaluation spanning for grids with an open condition. -/
lemma span_evalVec_grid (s : Set (σ → K)) (grid : σ → Finset K)
    (p : MvPolynomial σ K) (hp : p ≠ 0)
    (hd : ∀ i, degreeOf i p + d < (grid i).card)
    (hs : ∀ x, (∀ i, x i ∈ grid i) → eval x p ≠ 0 → x ∈ s) :
    Submodule.span K (evalVec d '' s) = ⊤ := by
  apply span_evalVec_of_test
  intro q hq hv
  have h : p * q = 0 := by
    apply eq_zero_of_eval_zero_at_prod_finset _ grid
    · intro i
      apply lt_of_le_of_lt _ (hd i)
      exact (degreeOf_mul_le _ _ _).trans
        (Nat.add_le_add_left ((degreeOf_le_totalDegree q i).trans hq) _)
    · intro x hx
      rw [map_mul]
      by_cases hz : eval x p = 0
      · rw [hz, zero_mul]
      rw [hv x (hs x hx hz), mul_zero]
  exact (mul_eq_zero.mp h).resolve_left hp

/-- Evaluation vectors on the complement of `p = 0` span, provided the field has more
than `p.totalDegree + d` elements. -/
lemma span_evalVec_open (p : MvPolynomial σ K) (hp : p ≠ 0)
    (hd : Infinite K ∨ p.totalDegree + d < Nat.card K) :
    Submodule.span K (evalVec d '' {x : σ → K | eval x p ≠ 0}) = ⊤ := by
  have hgrid : ∃ grid : Finset K, p.totalDegree + d < grid.card := by
    rcases finite_or_infinite K with h | h
    · let _ := Fintype.ofFinite K
      exact ⟨Finset.univ, by
        simpa only [Finset.card_univ, Nat.card_eq_fintype_card]
          using hd.resolve_left (not_infinite_iff_finite.mpr h)⟩
    · obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq K (p.totalDegree + d + 1)
      exact ⟨s, by rw [hs]; exact Nat.lt_succ_self _⟩
  obtain ⟨grid, hgrid⟩ := hgrid
  exact span_evalVec_grid _ (fun _ => grid) p hp
    (fun i => lt_of_le_of_lt (Nat.add_le_add_right (degreeOf_le_totalDegree p i) _) hgrid)
    (fun _ _ hx => hx)

/-- Most common evaluation spanning case. -/
lemma span_evalVec [Infinite K] (d : ℕ) :
    Submodule.span K (Set.range (fun x : σ → K => evalVec d x)) = ⊤ := by
  simpa using span_evalVec_open (d := d) (1 : MvPolynomial σ K) one_ne_zero
    (Or.inl inferInstance)

lemma exists_basis_evalVec {s : Set (σ → K)}
    (hs : Submodule.span K (evalVec d '' s) = ⊤) :
    ∃ x : Mon σ d → σ → K, (∀ i, x i ∈ s) ∧
      ∃ b : Module.Basis (Mon σ d) K (Mon σ d → K), ∀ i, b i = evalVec d (x i) := by
  classical
  let b := Module.Basis.ofSpan hs.ge
  let b' := b.reindex (b.indexEquiv (Pi.basisFun K (Mon σ d)))
  have h : ∀ i, ∃ x ∈ s, evalVec d x = b' i := by
    intro i
    have hr : Set.range b' ⊆ evalVec d '' s := by
      unfold b'
      rw [Module.Basis.range_reindex]
      exact Module.Basis.ofSpan_subset hs.ge
    exact hr ⟨i, rfl⟩
  choose x hx he using h
  exact ⟨x, hx, b', fun i => (he i).symm⟩

private lemma choose_sample {ι α : Type*} [Nonempty α] [Fintype ι]
    (v : α → ι → K) :
    ∃ t : ι → α, Submodule.span K (Set.range v) ≤ Submodule.span K (Set.range (v ∘ t)) := by
  obtain ⟨f, hf, hs, _⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range v)
  choose t ht using hf
  have hsiz : Fintype.card (Fin (Module.finrank K (Submodule.span K (Set.range v)))) ≤
      Fintype.card ι := by
    rw [Fintype.card_fin, ← Module.finrank_fintype_fun_eq_card K]
    exact Submodule.finrank_le _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hsiz
  refine ⟨Function.extend e t (fun _ => Classical.ofNonempty), ?_⟩
  apply hs.ge.trans
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨e i, by rw [Function.comp_apply, e.injective.extend_apply, ht]⟩

/-- Testing on no more than the polynomial space dimension many samples.
No assumption on field size. -/
lemma exists_eval_sample {α : Type*} [Nonempty α] (x : α → σ → K) (d : ℕ) :
    ∃ t : Mon σ d → α, ∀ p : MvPolynomial σ K, p.totalDegree ≤ d →
      (∀ i, eval (x (t i)) p = 0) → (∀ a, eval (x a) p = 0) := by
  obtain ⟨t, ht⟩ := choose_sample (fun a => evalVec d (x a))
  use t
  intro p hp hv a
  let f := dotProductBilin K K (coeffVec d p)
  rw [← coeffVec_dotProduct _ hp]
  change evalVec d (x a) ∈ LinearMap.ker f
  refine ((ht.trans (Submodule.span_le.mpr ?_)) (Submodule.subset_span ⟨a, rfl⟩))
  rintro _ ⟨i, rfl⟩
  change coeffVec d p ⬝ᵥ evalVec d (x (t i)) = 0
  rw [coeffVec_dotProduct _ hp, hv]

/-- Vector-valued coefficients lie in the span of the values. -/
lemma mem_of_sum_evalVec_mem [Infinite K]
    {V : Type*} [AddCommGroup V] [Module K V]
    (S : Submodule K V) (c : Mon σ d → V)
    (h : ∀ x : σ → K, (∑ m, evalVec d x m • c m) ∈ S)
    (m : Mon σ d) : c m ∈ S := by
  classical
  have H (u : Mon σ d → K) : (∑ i, u i • c i) ∈ S := by
    have hu : u ∈ Submodule.span K (Set.range (evalVec d)) := by
      rw [span_evalVec]
      exact Submodule.mem_top
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨x, rfl⟩ := hu
      exact h x
    | zero => simp
    | add x y _ _ hx hy =>
      simpa only [Pi.add_apply, add_smul, Finset.sum_add_distrib] using S.add_mem hx hy
    | smul a u _ hu =>
      simpa only [Pi.smul_apply, smul_assoc, Finset.smul_sum] using S.smul_mem a hu
  simpa [Pi.single_apply] using H (Pi.single m 1)

/-- Descent of coefficients from evaluation on the base field. -/
lemma coeff_mem_of_eval_mem [Infinite K]
    {R : Type*} [CommRing R] [Algebra K R]
    (S : Submodule K R) (p : MvPolynomial σ R)
    (h : ∀ x : σ → K, eval (fun i => algebraMap K R (x i)) p ∈ S)
    (m : σ →₀ ℕ) : coeff m p ∈ S := by
  let d := max m.degree p.totalDegree
  refine mem_of_sum_evalVec_mem S (coeffVec d p) ?_ ⟨m, le_max_left ..⟩
  intro x
  specialize h x
  rw [← coeffVec_dotProduct (d := d) _ (le_max_right ..), dotProduct_comm] at h
  simp only [Algebra.smul_def, map_evalVec]
  exact h

end OAI.NumberTheory.Transcendence.PolyAction

end
end
end

-- OAI.NumberTheory.Transcendence.MatrixApprox.Det
section

/-! # Determinant and inverse bounds -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

variable {n K : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n K} {h : ℝ}

section
variable [NormedCommRing K] [NormMulClass K] [Nontrivial K]

theorem MatSmall.norm_det_le (ha : MatSmall h A) :
    ‖A.det‖ ≤ exp (Fintype.card n * (log (Fintype.card n) + h)) := by
  refine le_trans (Matrix.det_le (abv := IsAbsoluteValue.toAbsoluteValue
    (norm : K → ℝ)) ha) ?_
  rw [nsmul_eq_mul, Real.exp_nat_mul, Real.exp_add, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine le_trans ?_ (pow_le_pow_left₀ (Nat.cast_nonneg _) (Real.le_exp_log _) _)
  exact_mod_cast Nat.factorial_le_pow _

theorem MatSmall.adjugate (ha : MatSmall h A) (h0 : 0 ≤ h) :
    MatSmall (Fintype.card n * (log (Fintype.card n) + h)) A.adjugate := by
  intro i j
  rw [adjugate_apply]
  apply MatSmall.norm_det_le
  intro k l
  by_cases hk : k = j
  · rw [hk, updateRow_self, Pi.single_apply]
    split
    · have h1 := (IsAbsoluteValue.toAbsoluteValue (norm : K → ℝ)).map_one
      exact le_trans h1.le (Real.one_le_exp h0)
    · simpa only [norm_zero] using Real.exp_nonneg h
  · rw [updateRow_ne hk]
    exact ha k l

end

theorem MatSmall.inv [NormedField K] (ha : MatSmall h A) (h0 : 0 ≤ h) {b : ℝ}
    (hd : exp (-b) ≤ ‖A.det‖) :
    MatSmall (b + Fintype.card n * (log (Fintype.card n) + h)) A⁻¹ := by
  rw [Matrix.inv_def]
  apply (ha.adjugate h0).smul
  rw [Ring.inverse_eq_inv, norm_inv]
  simpa only [one_div, Real.exp_neg, inv_inv] using one_div_le_one_div_of_le (Real.exp_pos _) hd

end OAI.NumberTheory.Transcendence.MatrixApprox

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.LoopD.Engine
section

/-!
# From path-drive gates to period rigidity

We build worlds on the contragredient affine representation (the polynomial
space): the two vertices are identical, comparisons and Galois action induced
by linear transformations. A translation followed by the constant-term
reading allows polynomial evaluation; this supplies enough probes by elementary
interpolation. A single gate for a moderate-complexity representation supplies
all the move matrices, simultaneously at two localization scales.

Combining with the world laws gives both rigidity in the label game and
measures (amplified case).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.LoopD

open Matrix MatrixApprox Mobile Arith PolyAction Drive MixedTate.Kalman Filter
open Real (exp log)
open Fintype (card)

namespace Engine

/-! ## Scalar bookkeeping -/

section

/-- Localization budget (ordinary). -/
def small (s : ℕ) : ℕ := 2^(s^120)

theorem small_def (s : ℕ) : small s = 2^(s^120) := rfl

/-- Localization budget (amplified). We can re-use it for complexity. -/
def large (s : ℕ) : ℕ := 2^(s^11000)

theorem large_def (s : ℕ) : large s = 2^(s^11000) := rfl

/-- Jet length. -/
def jets (s : ℕ) (B : ℝ) : ℕ := ⌈precision s * B / exp ((s:ℝ)^100)⌉₊

theorem jets_def (s : ℕ) (B : ℝ) : jets s B = ⌈precision s * B / exp ((s:ℝ)^100)⌉₊ := rfl

def cost (ι : Type) [Fintype ι] (d : ℕ) (H : ℝ) : ℝ :=
  d * (card ι + H)

def regCost (ι : Type) [Fintype ι] (c : Config) (H : ℝ) : ℝ :=
  cost (ι ⊕ ι ⊕ ι) (c.D ι) H

def actionCost (ι : Type) [Fintype ι] (s : ℕ) : ℝ :=
  (s:ℝ) + s + log (card ι) + s + log (card ι)

/-- Bounds used in the drive-to-world construction. `c` is the drive cost
constant; `C` the original comparison log bound. -/
structure Bounds (ι : Type) [Fintype ι] (C c d s : ℕ) (p : Nat.Primes) (B : ℝ) : Prop where
  n_ge : 2 ≤ level s p
  lo_ge : 2 ≤ small s
  lo_ge' : d ≤ small s
  hi_ge : small s ≤ large s
  comparison : cost ι d C ≤ s
  probe : cost ι d d ≤ s
  reads_inv : card (Mon ι d) * (log (card (Mon ι d)) + cost ι d d) ≤ s
  degree : (cfg s p B).D (Mon ι d) * d ≤ large s
  complexity : regCost (Mon ι d) (cfg s p B) (cost ι d 0) ≤ large s
  jets_ge : B ≤ jets s B
  jets_poly : (level s p * large s * large s)^c ≤ jets s B
  aux : ((level s p : ℝ) * large s)^c * jets s B ≤ exp (overhead s B)
  h_ge : (cfg s p B).goodPrec ≤ hcap s B
  height : (c:ℝ) * jets s B * log ((level s p : ℝ) * large s * large s) ≤ hcap s B
  good : (cfg s p B).goodPrec ≤ jets s B
  action : regCost (Mon ι d) (cfg s p B) (actionCost (Mon ι d) s) + 1 ≤ ampU s B
  rank : (small s : ℝ)⁻¹ ≤ (cfg s p B).rankRatio
  lo_frame : cost ι d (c * log (small s)) ≤ (cfg s p B).frameBound
  lo_loc : (cfg s p B).stepPrec (hcap s B) ≤ (small s : ℝ) * jets s B
  hi_frame : cost ι d (c * log (large s)) ≤ ampFrame s
  hi_loc : (alphabet s : ℝ)^100 * ampU s B ≤ (large s : ℝ) * jets s B

def EngineScales : Prop :=
  ∀ (ι : Type) [Fintype ι] (C c S : ℕ),
    ∃ k : ℕ, ∀ d s : ℕ, (d+2)^k ≤ s → S ≤ s ∧
      ∀ p : Nat.Primes, p.val ≤ s → ∀ B : ℝ, 1 ≤ B → Bounds ι C c d s p B

end

/-! ## Representation costs -/

variable {ι : Type} [Fintype ι] {d : ℕ} {H : ℝ}

lemma cost_nonneg (h : 0 ≤ H) : 0 ≤ cost ι d H := by
  unfold cost
  positivity

lemma card_le_cost (h : 0 ≤ H) :
    (card (Mon ι d) : ℝ) ≤ exp (cost ι d H) := by
  have h' : (d + 1 : ℝ) ^ card ι ≤ exp ((card ι : ℝ)*d) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
  refine le_trans (by exact_mod_cast Mon.card_le ι d) (h'.trans (Real.exp_le_exp.mpr ?_))
  unfold cost
  rw [mul_comm]
  gcongr
  exact le_add_of_nonneg_right h

lemma le_cost :
    ((card ι + 1) * exp H)^d ≤ exp (cost ι d H) := by
  rw [cost, Real.exp_nat_mul, Real.exp_add]
  gcongr
  exact Real.add_one_le_exp _

variable [DecidableEq ι]

lemma rep_bound {R : Type} [SeminormedCommRing R] [NormOneClass R] {g : AGL ι R}
    (h : 0 ≤ H) (hg : ∀ j, ‖g.coord j‖ ≤ exp H) :
    GLBound (cost ι d H) (rep d g) := by
  constructor <;> intro i j
  · rw [val_rep]
    exact (AGL.norm_sym_inv_le (Real.one_le_exp h) hg j i).trans le_cost
  · rw [← map_inv, val_rep, inv_inv]
    exact (AGL.norm_sym_le (Real.one_le_exp h) hg j i).trans le_cost

lemma shift_bound {x : ι → ℤ} (hx : ∀ i, (x i).natAbs ≤ d) :
    GLBound (cost ι d d) (rep d (AGL.shift x)) := by
  have h (i) : ‖x i‖ ≤ exp d := by
    rw [Int.norm_eq_abs, ← Int.cast_abs, ← Nat.cast_natAbs]
    exact (Nat.cast_le.mpr (hx i)).trans
      (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))
  apply rep_bound (by positivity)
  rintro (⟨i, j⟩ | ⟨i, j⟩ | ⟨i⟩ | ⟨i⟩)
  · by_cases hij : i = j <;> simp [AGL.coord, one_apply, hij, Real.exp_nonneg]
  · by_cases hij : i = j <;> simp [AGL.coord, one_apply, hij, Real.exp_nonneg]
  · exact h _
  · simpa [AGL.coord, ← AGL.shift_neg] using h i

section
variable {c : Config}

omit [Fintype ι] in
lemma blocks {R : Type} [CommRing R] (P : R → Prop) (p0 : P 0) (p1 : P 1)
    {M : Matrix ι ι R} (hM : ∀ i j, P (M i j)) :
    ∀ i j : ι ⊕ ι ⊕ ι, P (fromBlocks M 0 0 1 i j)
  | .inl i, .inl j => hM i j
  | .inl _, .inr _ => p0
  | .inr _, .inl _ => p0
  | .inr i, .inr j => by
    by_cases h : i = j
    · simpa [h] using p1
    · simpa [one_apply, h] using p0

lemma reg_bound {R : Type} [SeminormedCommRing R] [NormOneClass R]
    {M : Matrix ι ι R} (h : 0 ≤ H) (hM : MatSmall H M) :
    MatSmall (regCost ι c H) (registerMat c M) := by
  have h0 : ‖(0:R)‖ ≤ exp H := by rw [norm_zero]; positivity
  have h1 : ‖(1:R)‖ ≤ exp H := by rw [norm_one]; exact Real.one_le_exp h
  intro i j
  refine le_trans ?_ le_cost
  apply norm_affMat_le (Real.one_le_exp h) _ (fun _ => h0)
  exact blocks (fun x => ‖x‖ ≤ exp H) h0 h1 hM

lemma reg_degree {σ : Type} {k : ℕ} {M : Matrix ι ι (MvPolynomial σ ℤ)}
    (hM : ∀ i j, (M i j).totalDegree ≤ k) (i j) :
    (registerMat c M i j).totalDegree ≤ c.D ι * k :=
  totalDegree_affMat_le
    (blocks (fun p : MvPolynomial σ ℤ => p.totalDegree ≤ k) (by simp) (by simp) hM)
    (by simp) i j

lemma map_reg {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (M : Matrix ι ι R) :
    (registerMat c M).map φ = registerMat c (M.map φ) := by
  simp [registerMat, map_affMat_linear, fromBlocks_map]

def request (d : ℕ) (c : Config) :
    AGL ι ℂ →* Matrix (Joint (Mon ι d) c) (Joint (Mon ι d) c) ℂ where
  toFun g := registerMat c (rep d g).val
  map_one' := by simp [registerMat, fromBlocks_one]
  map_mul' g h := by simp [registerMat, ← affMat_mul_linear, fromBlocks_multiply]

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm in
lemma request_small {A : ℕ} (hd : c.D (Mon ι d) * d ≤ A)
    (h : regCost (Mon ι d) c (cost ι d 0) ≤ A) : SmallRep A (request (ι := ι) d c) := by
  have h0 : 0 ≤ cost ι d 0 := cost_nonneg le_rfl
  have h' := Real.exp_le_exp.mpr h
  refine ⟨(card_le_cost h0).trans h', ?_⟩
  intro i j
  refine ⟨registerMat c (AGL.symInvPoly ι d)ᵀ i j, ?_, ?_, ?_⟩
  · refine (reg_degree ?_ i j).trans hd
    exact fun i j => AGL.totalDegree_symInvPoly_le j i
  · rw [← MvPolynomial.norm_eq_sum]
    refine (reg_bound h0 ?_ i j).trans h'
    intro i j
    refine (AGL.norm_symInvPoly_le j i).trans ?_
    simpa only [Real.exp_zero, mul_one] using le_cost (ι := ι) (d := d) (H := 0)
  · intro g
    change ((registerMat c (AGL.symInvPoly ι d)ᵀ).map
      (MvPolynomial.aeval g.coord).toRingHom) i j = registerMat c (rep d g).val i j
    rw [map_reg, transpose_map, val_rep]
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AGL.map_symInvPoly]

end

/-! ## Spanning probes by evaluating on a grid -/

def paths (x : Mon ι d → ι → ℤ) (a : Mon ι d) : GL (Mon ι d) ℤ :=
  rep d (AGL.shift (x a))

lemma exists_probes :
    ∃ x : Mon ι d → ι → ℤ, (∀ a i, (x a i).natAbs ≤ d) ∧
      IsUnit (reads 0 (paths x)).det := by
  let G : Finset ℂ := (Finset.range (d+1)).map ⟨Nat.cast, Nat.cast_injective⟩
  have hd (i : ι) : MvPolynomial.degreeOf i (1 : MvPolynomial ι ℂ) + d < G.card := by
    simp [G]
  obtain ⟨y, hy, b, hb⟩ := exists_basis_evalVec
    (span_evalVec_grid {y : ι → ℂ | ∀ i, y i ∈ G} (fun _ => G) 1 one_ne_zero hd
      (fun _ h _ => h))
  have h (a : Mon ι d) (i : ι) : ∃ z : ℤ, z.natAbs ≤ d ∧ (z:ℂ) = y a i := by
    obtain ⟨m, hm, e⟩ := Finset.mem_map.mp (hy a i)
    refine ⟨m, ?_, ?_⟩
    · simpa using hm
    · simpa using e
  choose z hz ez using h
  refine ⟨fun a => -(z a), ?_, ?_⟩
  · simpa using hz
  rw [← isUnit_iff_isUnit_det, ← linearIndependent_rows_iff_isUnit]
  convert b.linearIndependent using 1
  ext a i
  change Int.castRingHom ℂ ((rep d (AGL.shift (-z a))).val 0 i) = b a i
  rw [hb, rep_shift_read, map_evalVec]
  simp [ez]

lemma reads_inverse {T : ι → GL ι ℤ} {r : ι}
    (h : 0 ≤ H) (hT : ∀ a, GLBound H (T a)) (hu : IsUnit (reads r T).det) :
    MatSmall (card ι * (log (card ι) + H)) (reads r T)⁻¹ := by
  have hm : MatSmall H (reads r T) := fun a i => (hT a).complex.mat r i
  have hd : exp (-0) ≤ ‖(reads r T).det‖ := by
    let det := (Matrix.of (fun a i => (T a).val r i)).det
    have e : (det : ℂ) = (reads r T).det :=
      (Int.castRingHom ℂ).map_det _
    have hne : det ≠ 0 := by
      intro h
      rw [h, Int.cast_zero] at e
      exact hu.ne_zero e.symm
    rw [← e, neg_zero, Real.exp_zero, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hne
  simpa only [zero_add] using hm.inv h hd

/-! ## Building the world -/

variable {K : IntermediateField ℚ ℂ}

/-- Gates and probes for a specific choice of parameters. -/
structure Kit (V : Vertex K ι) (C c d s : ℕ) (p : Nat.Primes) (B : ℝ) where
  bounds : Bounds ι C c d s p B
  comparison : GLBound s (lin d V.P)
  x : Mon ι d → ι → ℤ
  hx : ∀ a i, (x a i).natAbs ≤ d
  unit : IsUnit (reads 0 (paths x)).det
  D : Deck K ι (level s p)
  good : D.Good V c (large s)
  gate : Gate V D (request d (cfg s p B)) 1 c (large s) (large s) (jets s B)

variable {V : Vertex K ι} {C c s : ℕ} {p : Nat.Primes} {B : ℝ}

namespace Kit
variable (t : Kit V C c d s p B)

abbrev Aux := t.D.H × Fin (jets s B)

def y (v : Bool) (a : (Mon ι d)) : ι → ℤ :=
  if v then -t.x a else t.x a

lemma y_bound (v a i) : (t.y v a i).natAbs ≤ d := by
  cases v <;> simpa [y] using t.hx a i

def cube (v : Bool) (a : (Mon ι d)) : Cube ι (large s) :=
  ⟨t.y v a, fun i => ((t.y_bound v a i).trans t.bounds.lo_ge').trans t.bounds.hi_ge⟩

def w : World (Mon ι d) (cfg s p B) t.Aux where
  P _ := lin d V.P
  r := 0
  handle _ i := rep d (t.D.frame i.1)
  Param := Unit
  move v a := (t.gate.mat (t.cube v a)).map MvPolynomial.C
  H := hcap s B

lemma atPlace {R : Type} [CommRing R] (σ : qbar →+* R) (u v a) :
    t.w.atPlace σ u v a = (t.gate.mat (t.cube v a)).map σ := by
  ext i j
  exact MvPolynomial.eval₂Hom_C σ u _

lemma valid : t.w.Valid where
  P_bound _ := t.comparison
  reader := lin_reader d V.P
  H_ge := t.bounds.h_ge
  height := by
    apply Charge.of_tuple _ (t.gate.height.trans t.bounds.height)
    intro v h _ hv u _ v' a
    rw [t.atPlace]
    exact fun i j => hv (t.cube v' a, i, j)

lemma card_le : (card t.Aux : ℝ) ≤ exp (overhead s B) := by
  simp only [Aux, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  refine le_trans ?_ t.bounds.aux
  gcongr
  exact_mod_cast t.good.card

lemma remarks (σ : GK K) :
    t.w.Remarks σ (lin d (V.galMod (level s p) σ)) := by
  let g := V.galMod (level s p) σ
  let π : Equiv.Perm t.Aux := (t.D.gal σ).prodCongr (Equiv.refl _)
  have hh (v i) : t.w.handle v (π i) * 1 = lin d g * t.w.handle v i := by
    rw [mul_one]
    change rep d (t.D.frame (t.D.gal σ i.1)) =
      rep d (AGL.linear g) * rep d (t.D.frame i.1)
    rw [t.good.frame_gal, map_mul]
  refine ⟨fun _ => π, ⟨lin d g, 1, hh _, hh _, lin_reader d g⟩, ?_⟩
  intro u hu
  refine ⟨u, hu, fun v a => ?_⟩
  rw [atPlace, atPlace]
  ext i j
  exact congrArg refHom (t.gate.invariant (t.cube v a) σ
    i.1.1 i.1.2 i.2 j.1.1 j.1.2 j.2)

lemma action (v) (g : AGL ι ℤ) :
    request d (cfg s p B) (V.dR g) =
      registerMat (cfg s p B) (t.w.action v (rep d g)).val := by
  refine congrArg (fun a : GL (Mon ι d) ℂ => registerMat (cfg s p B) a.val)
    (show rep d (V.dR g) = t.w.action v (rep d g) from ?_)
  have e : V.dR g =
      AGL.linear V.P * AGL.map (Int.castRingHom ℂ) g * (AGL.linear V.P)⁻¹ := rfl
  rw [e, map_mul, map_mul, map_inv, ← map_rep]
  rfl

def T (v : Bool) (a : (Mon ι d)) := rep d (AGL.shift (t.y v a))

def perm (v : Bool) (a : (Mon ι d)) : Equiv.Perm t.Aux :=
  (t.D.move (t.y v a)).prodCongr (Equiv.refl _)

lemma T_true (a) : t.T true a = (t.T false a)⁻¹ := by
  simp [T, y, AGL.shift_neg]

lemma perm_true (a) : t.perm true a = (t.perm false a).symm := by
  have h0 := t.good.move_add 0 0
  rw [add_zero] at h0
  have h0' : t.D.move 0 = 1 := mul_left_cancel (h0.symm.trans (mul_one _).symm)
  have h : t.D.move (t.y true a) = (t.D.move (t.y false a))⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← t.good.move_add]
    simpa [y] using h0'
  unfold perm
  rw [h]
  rfl

lemma T_bound (v a) : GLBound s (t.T v a) :=
  (shift_bound (t.y_bound v a)).mono t.bounds.probe

lemma handle (v a i) :
    t.w.handle (!v) (t.perm v a i) = glCast _ (t.T v a) * t.w.handle v i := by
  change rep d (t.D.frame (t.D.move (t.y v a) i.1)) =
    glCast _ (rep d (AGL.shift (t.y v a))) * rep d (t.D.frame i.1)
  rw [t.good.frame_move, map_mul, glCast, map_rep, AGL.map_shift]
  rfl

lemma ref (u v a) :
    MatSmall (-((jets s B) : ℝ)) (t.w.atPlace refHom u v a - t.w.ideal v (t.T v a) (t.perm v a)) := by
  have e : t.D.ideal V (request d (cfg s p B)) (jets s B) (t.y v a) =
      t.w.ideal v (t.T v a) (t.perm v a) := by
    ext ⟨⟨i,r⟩,i'⟩ ⟨⟨j,r'⟩,j'⟩
    simp [Deck.ideal, World.ideal, perm, t.action v, T]
  rw [← e, t.atPlace]
  simpa only [Nat.cast_one, one_mul] using! t.gate.ref (t.cube v a)

lemma goodAt (u) : t.w.GoodAt u := by
  have rk : 0 ≤ ((cfg s p B)).moveRank (Mon ι d) t.Aux := by
    unfold Config.moveRank Config.rankRatio
    positivity
  have near := fun v a => (t.ref u v a).near.mono rk (neg_le_neg t.bounds.good)
  refine ⟨t.T false, t.perm false, t.T_bound false, ?_, t.handle false, near false, ?_⟩
  · have hT (a) : GLBound (cost ι d d) (paths t.x a) := shift_bound (t.hx a)
    have h0 : 0 ≤ cost ι d d := cost_nonneg (by positivity)
    exact ⟨_, (reads_inverse h0 hT t.unit).mono t.bounds.reads_inv, nonsing_inv_mul _ t.unit⟩
  · intro a
    rw [← t.T_true, ← t.perm_true]
    exact near true a

lemma smallAt (u v a) :
    MatSmall (ampU s B) (t.w.atPlace refHom u v a) := by
  have ha : GLBound (actionCost (Mon ι d) s) (t.w.action v (t.T v a)) :=
    (t.comparison.mul (t.T_bound v a).complex).mul t.comparison.inv
  have ha0 : 0 ≤ actionCost (Mon ι d) s := by
    have hl : 0 ≤ log (card (Mon ι d)) := Real.log_natCast_nonneg _
    unfold actionCost
    positivity
  have hi : MatSmall (regCost (Mon ι d) (cfg s p B) (actionCost (Mon ι d) s)) (t.w.ideal v (t.T v a) (t.perm v a)) := by
    intro i j
    simp only [World.ideal, of_apply]
    split
    · exact reg_bound ha0 ha.mat _ _
    · rw [norm_zero]
      positivity
  have h := (t.ref u v a).add hi
  rw [sub_add_cancel, max_eq_right (le_trans (neg_nonpos.mpr (Nat.cast_nonneg _))
    (show 0 ≤ regCost (Mon ι d) (cfg s p B) (actionCost (Mon ι d) s) from cost_nonneg ha0))] at h
  exact h.mono t.bounds.action

/-! ### Localization -/

def frames (R : ℕ) (_v : Bool) (i : t.Aux) : GL (Mon ι d) ℤ := rep d (t.D.tile R i.1)

lemma frames_handle {R : ℕ} (v : Bool) (i j : t.Aux)
    (h : t.D.center R i.1 = t.D.center R j.1) :
    glCast _ (t.frames R (!v) i * (t.frames R v j)⁻¹) =
      t.w.handle (!v) i * (t.w.handle v j)⁻¹ := by
  unfold frames glCast
  rw [map_mul, map_inv, map_rep, map_rep]
  change _ = rep d (t.D.frame i.1) * (rep d (t.D.frame j.1))⁻¹
  unfold Deck.center at h
  rw [inv_mul_eq_iff_eq_mul] at h
  rw [h, map_mul, map_mul, map_inv, mul_assoc, mul_inv_cancel_right]

lemma localAt {R : ℕ} (hl : small s ≤ R) (hu : R ≤ large s) {F P : ℝ}
    (hf : cost ι d (c * log R) ≤ F) (hp : P ≤ (R:ℝ)*(jets s B)) (u) : t.w.LocalAt u F P := by
  have hrs : 0 < (small s : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide) t.bounds.lo_ge
  have hr := t.bounds.lo_ge.trans hl
  have hl' : (small s : ℝ) ≤ R := by exact_mod_cast hl
  refine ⟨t.frames R, ?_, ?_⟩
  · intro v i
    have hh : 0 ≤ (c:ℝ)*log R :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
    refine (rep_bound hh ?_).mono hf
    intro j
    rw [Int.norm_eq_abs, ← Int.cast_abs, ← Nat.cast_natAbs,
      Real.exp_nat_mul, Real.exp_log (hrs.trans_le hl')]
    exact_mod_cast t.good.small hr hu _ _
  intro v a
  obtain ⟨M, hm, near⟩ := t.gate.loc (t.cube v a) hr hu
    (fun i => ((t.y_bound v a i).trans t.bounds.lo_ge').trans hl)
  choose z hz he using hm
  let U : Matrix t.Aux t.Aux ℂ := .of fun i j => z i.1 i.2 j.1 j.2
  refine ⟨U, fun i j h => t.frames_handle v i j (hz i.1 i.2 j.1 j.2 h), ?_⟩
  have e : M = t.w.fromFrames v (t.frames R) U := by
    ext ⟨⟨i,r⟩,i'⟩ ⟨⟨j,r'⟩,j'⟩
    rw [he, t.action v, map_mul, map_inv]
    rfl
  rw [← e, t.atPlace]
  refine near.mono ?_ (neg_le_neg hp)
  rw [div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right ((inv_anti₀ hrs hl').trans t.bounds.rank) (by positivity)

lemma inputs : WorldInputs t.w ((lin d).comp (V.galMod (level s p))) where
  card_le := t.card_le
  valid := t.valid
  capped := le_rfl
  localizes u _ := t.localAt le_rfl t.bounds.hi_ge t.bounds.lo_frame t.bounds.lo_loc u
  remarks := t.remarks

lemma goodAmp : t.w.GoodAmp (ampFrame s) (ampU s B) :=
  ⟨0, t.goodAt 0, t.smallAt 0,
    t.localAt t.bounds.hi_ge le_rfl t.bounds.hi_frame t.bounds.hi_loc 0⟩

end Kit

/-! ## Consequences -/

/-- A matrix pair supported by a good world. -/
def Supported (s : ℕ) (p : Nat.Primes) (B : ℝ) (P : GL ι ℂ)
    (gal : GK K →* GL ι (ZMod (level s p))) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J)
    (w : World ι (cfg s p B) J), w.P false = P ∧ WorldInputs w gal ∧
      w.GoodAmp (ampFrame s) (ampU s B)

lemma Kit.supported (t : Kit V C c d s p B) (hb : 1 ≤ B) :
    Supported s p B (lin d V.P) ((lin d).comp (V.galMod (level s p))) := by
  have hm : 1 ≤ jets s B := by exact_mod_cast hb.trans t.bounds.jets_ge
  have : NeZero (jets s B) := ⟨Nat.ne_of_gt hm⟩
  exact ⟨t.Aux, inferInstance, inferInstance, inferInstance, t.w, rfl, t.inputs, t.goodAmp⟩

variable {Q : Prop}

/-- Package the uniformity. -/
def Supply (Q : Prop) (P : GL ι ℂ)
    (gal : GK K →* GL ι (ZMod (level s p))) : Prop :=
  ∃ B₀ : ℝ, 1 ≤ B₀ ∧ (Q → B₀ = 1) ∧ ∀ B ≥ B₀, Supported s p B P gal

lemma supply_lin (sc : EngineScales) (hv : V.Ready Q) (p : Nat.Primes) (S : ℕ) :
    ∃ k : ℕ, ∀ d s : ℕ, (d+2)^k ≤ s →
      S ≤ s ∧ p.val ≤ s ∧ Supply Q (lin d V.P) ((lin d).comp (V.galMod (level s p))) := by
  obtain ⟨C, hC⟩ : ∃ C : ℕ, ∀ j, ‖(AGL.linear V.P).coord j‖ ≤ exp C := by
    obtain ⟨b, hb⟩ := (Set.finite_range (fun j => ‖(AGL.linear V.P).coord j‖)).bddAbove
    refine ⟨⌈log b⌉₊, fun j => ?_⟩
    exact (hb (Set.mem_range_self j)).trans (Real.le_exp_of_log_le (Nat.le_ceil _))
  obtain ⟨c, _, decks⟩ := hv 1
  obtain ⟨k, hk⟩ := sc ι C c (max S p.val)
  refine ⟨k, fun d s hs => ?_⟩
  obtain ⟨hs, bd⟩ := hk d s hs
  obtain ⟨hs, hp⟩ := max_le_iff.mp hs
  have h₀ := bd p hp 1 le_rfl
  have hi := h₀.lo_ge.trans h₀.hi_ge
  obtain ⟨D, hD⟩ := decks h₀.n_ge hi
  refine ⟨hs, hp, max 1 D.threshold, le_max_left _ _, ?_, ?_⟩
  · intro hQ
    simp [hD.quant hQ]
  intro B hb
  obtain ⟨hb, ht⟩ := max_le_iff.mp hb
  have h := bd p hp B hb
  have ht' : D.threshold ≤ jets s B := by exact_mod_cast ht.trans h.jets_ge
  obtain ⟨g⟩ := hD.gate hi h.jets_poly ht' (request_small h.degree h.complexity)
  obtain ⟨x, hx, hu⟩ := exists_probes (ι := ι) (d := d)
  have cmp := (rep_bound (Nat.cast_nonneg _) hC).mono h.comparison
  exact Kit.supported ⟨h, cmp, x, hx, hu, D, hD.toGood, g⟩ hb

lemma supply_rho [Closure] (sc : EngineScales) (hv : V.Ready Q) (p : Nat.Primes) (S : ℕ) :
    ∃ k : ℕ, ∀ d s : ℕ, (d+2)^k ≤ s →
      S ≤ s ∧ p.val ≤ s ∧ Supply Q (rho d V.P) ((rho d).comp (V.galMod (level s p))) := by
  obtain ⟨k, hk⟩ := supply_lin sc (hv.copies ι) p S
  refine ⟨k, fun d s hs => ?_⟩
  have e : (rho d).comp (V.galMod (level s p)) =
      (lin d).comp ((V.copies ι).galMod (level s p)) := by
    refine MonoidHom.ext (fun σ => ?_)
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Vertex.copies_galMod]
    rfl
  rw [e]
  exact hk d s hs

lemma continuous_rho (hv : Continuous V.gal) (d s : ℕ) (p : Nat.Primes) :
    Continuous ((rho d).comp (V.galMod (level s p))) :=
  Continuous.comp (g := rho d) continuous_of_discreteTopology (V.continuous_galMod hv _)

end Engine

open Engine

theorem DRigid.assemblyStep [Closure] (sc : EngineScales)
    (law : WorldLaw) (control : ControlLaw) : DRigid := by
  intro K _ ι _ _ V hv hc d p
  obtain ⟨k, hk⟩ := supply_rho sc hv p 0
  unfold WorldLaw at law
  unfold ControlLaw at control
  filter_upwards [eventually_ge_atTop ((d+2)^k), law, control] with s hs hw hctrl
  obtain ⟨_, _, B₀, _, _, sup⟩ := hk d s hs
  filter_upwards [eventually_ge_atTop B₀] with B hB
  obtain ⟨J, _, _, _, w, e, input, u, good, _⟩ := sup B hB
  apply hctrl _ _ _ _ _ (continuous_rho hc d s p)
  rw [← e]
  apply hw _ _ _ _ _ _ _ input
  obtain ⟨T, π, h⟩ := good
  exact ⟨T, π, u, h⟩

theorem DAmp.assemblyStep [Closure] (sc : EngineScales)
    (law : AmpLaw) : DAmp := by
  obtain ⟨S, hl⟩ := eventually_atTop.mp law
  intro K _ ι _ _ V Q hv hc
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  obtain ⟨k, hk⟩ := supply_rho sc hv p S
  refine ⟨k, fun d s hs => ?_⟩
  obtain ⟨hs, hp, B₀, h₀, hQ, sup⟩ := hk d s hs
  refine ⟨B₀, h₀, hQ, ?_⟩
  intro B hB L _ hL
  apply lower_of_ne
  intro B' hB'
  obtain ⟨J, _, _, _, w, e, input, good⟩ := sup B' (hB.trans hB')
  rw [← e]
  let inc := Subgroup.inclusion (GK_antitone hL)
  have hinc : Continuous inc := continuous_subtype_val.subtype_mk _
  exact hl s hs p B' L _ _ w (((rho d).comp (V.galMod (level s p))).comp inc)
    hp ((continuous_rho hc d s p).comp hinc)
    { input with remarks := fun σ => input.remarks (inc σ) } good

end OAI.NumberTheory.Transcendence.LoopD

end
end

-- OAI.NumberTheory.Transcendence.MixedTate.LoopD.Qual
section

/-!
# Qualitative de Rham stability, drive version

This is the analogue of D needed for the second paper; also used for
qualitative results related to papers 3, 4. It holds for the drive comparison
matrix directly. This interface is deliberately independent of motives,
algebraic groups, Hodge theory and of specific constructions of drives.
-/

section

namespace OAI.NumberTheory.Transcendence.LoopD

open Matrix MvPolynomial

/-- Right stability of algebraic relations of the comparison matrix.
No extension of the field is necessary; one can use *any* absolute Galois
element. (Allows any prime and any embedding of the p-adics.) -/
def DQual : Prop :=
  ∀ {K : IntermediateField ℚ ℂ} [NumberField K] {ι : Type} [DecidableEq ι] [Fintype ι]
    (V : Drive.Vertex K ι),
  V.Ready False → Continuous V.gal →
  ∀ f : MvPolynomial (ι × ι) K,
    aeval (fun i => V.P.val i.1 i.2) f = 0 →
  ∀ (p : Nat.Primes) (e : ℤ_[p.val] →+* ℂ) (σ : GK K),
    aeval (fun i =>
      (V.P * GeneralLinearGroup.map (e.comp (ZHat.proj p)) (V.gal σ)).val i.1 i.2) f = 0

theorem DQual.rat (d : DQual) {K : IntermediateField ℚ ℂ} [NumberField K] {ι : Type}
    [DecidableEq ι] [Fintype ι] (V : Drive.Vertex K ι)
    (h : V.Ready False) (hc : Continuous V.gal)
    (f : MvPolynomial (ι × ι) ℚ) (hf : aeval (fun i => V.P.val i.1 i.2) f = 0)
    (p : Nat.Primes) (e : ℤ_[p.val] →+* ℂ) (σ : GK K) :
    aeval (fun i =>
      (V.P * GeneralLinearGroup.map (e.comp (ZHat.proj p)) (V.gal σ)).val i.1 i.2) f = 0 := by
  rw [← aeval_map_algebraMap K] at hf ⊢
  exact d V h hc _ hf p e σ

end OAI.NumberTheory.Transcendence.LoopD

end
end

-- OAI.NumberTheory.Transcendence.MixedTate.LoopD.Transfer
section

/-!
# Polynomial tests of the comparison matrix

We pass from linear readings in the contragredient polynomial representation
to arbitrary polynomial tests of the comparison matrix itself.

* Up to multinomial factors, a single integral vector in the polynomial
  representation encodes the monomials in entries of the inverse matrix.
* Qualitative rigidity then gives stability of **all** polynomial relations
  by the absolute Galois action (on the Betti side).
* The amplified lower bound similarly gives the linear hybrid measure, and
  in particular the quantitative conclusion needed for curve periods.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.LoopD

open Matrix Groups MvPolynomial PolyAction Arith
open Real (exp log)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-! ## Trace vector -/

namespace Trace

def weight {σ : Type} (m : Mon σ d) : ℕ := m.val.multinomial

/-- Universal integral pulse, the coefficients of the truncated geometric
series of the trace. -/
def seed (ι : Type) [DecidableEq ι] (d : ℕ) : Mon (ι × ι) d → ℤ :=
  fun m => weight m * evalVec d (fun i => if i.1 = i.2 then 1 else 0) m

/-- Dual coordinates to read the evaluation of p from that pulse. -/
def test (d : ℕ) (p : MvPolynomial (ι × ι) qbar) (m : Mon (ι × ι) d) : qbar :=
  p.coeff m.val / weight m

variable {σ : Type}

lemma weight_dvd (m : Mon σ d) : weight m ∣ d.factorial := by
  refine dvd_trans ?_ (Nat.factorial_dvd_factorial m.le)
  rw [Finsupp.degree_apply, ← Nat.multinomial_spec, weight, Finsupp.multinomial_eq]
  exact dvd_mul_left ..

lemma weight_ne (m : Mon σ d) : weight m ≠ 0 :=
  ne_zero_of_dvd_ne_zero d.factorial_ne_zero (weight_dvd m)

section
variable [Fintype σ]

/-- Sum of the first powers (0 through d) of a linear form. -/
def series (d : ℕ) (x : σ → ℂ) : MvPolynomial σ ℂ :=
  ∑ n ∈ Finset.range (d + 1), (∑ i, x i • X i)^n

lemma degree_series (d : ℕ) (x : σ → ℂ) : (series d x).totalDegree ≤ d := by
  refine totalDegree_finsetSum_le fun n hn => (totalDegree_pow ..).trans ?_
  exact (Nat.mul_le_mul (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
    (totalDegree_finsetSum_le fun i _ => (totalDegree_smul_le ..).trans (totalDegree_X ..).le)).trans
      (mul_one d).le

lemma coeffVec_series (x : σ → ℂ) (m : Mon σ d) :
    coeffVec d (series d x) m = weight m * evalVec d x m := by
  simp [series, coeffVec_apply, coeff_sum, coeff_linearCombination_X_pow_of_fintype,
    show m.val.sum (fun _ n => n) = m.val.degree from rfl, m.le, weight, evalVec]

end

lemma bind_series (g : GL ι ℂ) :
    bind₁ (affine (glCopies ι g).val 0)
      (series d (fun i => if i.1 = i.2 then 1 else 0)) =
    series d (fun i => g.val i.1 i.2) := by
  have tr : bind₁ (affine (glCopies ι g).val 0)
      (∑ i : ι × ι, (if i.1 = i.2 then (1:ℂ) else 0) • X i)
      = ∑ i : ι × ι, g.val i.1 i.2 • X i := by
    simp [Fintype.sum_prod_type, ite_smul]
    simp [affine, Fintype.sum_prod_type, glCopies_val_apply, smul_eq_C_mul, apply_ite C,
      ite_mul]
  simp_rw [series, map_sum, map_pow, tr]

/-- The key identity. Think of the variables `Xᵢⱼ` grouped by their first index,
so `glCopies` acts separately on each row. Substituting with the inverse
then sends the trace to the generic linear combination with coefficients the
matrix entries of the inverse. Looking at powers picks up all the monomials. -/
lemma rho_seed (g : GL ι ℂ) (m : Mon (ι × ι) d) :
    ((rho d g).val *ᵥ (fun k => (seed ι d k : ℂ))) m =
      weight m * evalVec d (fun i => g⁻¹.val i.1 i.2) m := by
  have h : (fun k => (seed ι d k : ℂ)) =
      coeffVec d (series d (fun i => if i.1 = i.2 then 1 else 0)) := by
    funext k
    rw [coeffVec_series, seed, Int.cast_mul, Int.cast_natCast]
    change _ * Int.castRingHom ℂ (evalVec ..) = _
    rw [map_evalVec]
    simp
  rw [h, rho_mulVec_coeffVec _ _ (degree_series ..), bind_series, coeffVec_series]

lemma reading_seed (p : MvPolynomial (ι × ι) qbar) (hp : p.totalDegree ≤ d)
    (g : GL ι ℂ) :
    reading (rho d g) (test d p) (seed ι d) = aeval (fun i => g⁻¹.val i.1 i.2) p := by
  refine Eq.trans ?_ (map_coeffVec_dotProduct (algebraMap qbar ℂ) _ hp)
  apply Finset.sum_congr rfl
  intro m _
  change algebraMap qbar ℂ (test d p m) * _ = _
  rw [rho_seed, test, map_div₀, map_natCast, ← mul_assoc,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (weight_ne m))]
  rfl

omit [Fintype ι] [DecidableEq ι] in
lemma test_mem (K : IntermediateField ℚ ℂ) (p : MvPolynomial (ι × ι) qbar)
    (hp : ∀ m, (↑(p.coeff m : qbar) : ℂ) ∈ K) (m : Mon (ι × ι) d) :
    (test d p m : ℂ) ∈ K := by
  change algebraMap qbar ℂ (test d p m) ∈ K
  rw [test, map_div₀, map_natCast]
  exact K.div_mem (hp _) (K.natCast_mem _)

private lemma factorial_le (n : ℕ) : (n.factorial : ℝ) ≤ 2 ^ (n ^ 2) := by
  have : n.factorial ≤ (2 ^ n)^n :=
    n.factorial_le_pow.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)
  rw [sq, pow_mul]
  exact_mod_cast this

lemma norm_seed (m : Mon (ι × ι) d) : ‖seed ι d m‖ ≤ 2 ^ (d ^ 2) := by
  rw [seed, norm_mul, evalVec_prod, norm_prod]
  have w : ‖(weight m : ℤ)‖ ≤ d.factorial := by
    rw [Int.norm_eq_abs, Int.cast_natCast, Nat.abs_cast]
    exact_mod_cast Nat.le_of_dvd d.factorial_pos (weight_dvd m)
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (w.trans (factorial_le _))
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro i _
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (by split <;> simp)

omit [DecidableEq ι] in
/-- Encoding a polynomial as a reader costs just the log of a factorial in
height: locally we budget the scalar 1/(d!), and at infinity also a numerator
of size at most d!. -/
lemma height_test (d : ℕ) (p : MvPolynomial (ι × ι) qbar) :
    affineHeight (test d p) ≤ affineHeight p.coeff + d^2 := by
  have hp : (Set.range p.coeff).Finite := (AddMonoidAlgebra.coeff p).finite_range
  let N : qbar := d.factorial
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
  let charge (v : Emb qbar) :=
    v.logsAff p.coeff + v.arch (d^2) - log (v.abv N)
  have total : (Emb.mean qbar) charge = affineHeight p.coeff + d^2 := by
    unfold charge
    rw [Emb.mean_sub, Emb.mean_add, Emb.mean_logsAff hp, Emb.mean_arch,
      Emb.product_formula, sub_zero]
  have cast (v : Emb qbar) (n : ℕ) (hn : n ≤ d.factorial) :
      v.abv (n : qbar) ≤ exp (v.arch (d^2)) := by
    rw [← Int.cast_natCast]
    apply v.abv_intCast_le
    rw [Int.cast_natCast, Nat.abs_cast, ← Nat.cast_pow,
      ← mul_one (↑(d^2) : ℝ), Real.exp_nat_mul]
    exact (Nat.cast_le.mpr hn).trans ((factorial_le _).trans
      (pow_le_pow_left₀ (by norm_num) (by simpa [one_add_one_eq_two] using Real.add_one_le_exp 1) _))
  rw [← total]
  apply Emb.affineHeight_le (Set.finite_range _)
  · exact ((Emb.light_logsAff hp).add (Emb.light_arch _)).sub (Emb.light_log _)
  · intro v
    exact sub_nonneg.mpr (((Real.log_le_iff_le_exp (v.abv.pos hN)).mpr
      (cast v d.factorial le_rfl)).trans (le_add_of_nonneg_left (v.logsAff_nonneg hp)))
  · intro v m
    obtain ⟨n, hn⟩ := weight_dvd m
    have le : n ≤ d.factorial :=
      Nat.le_of_dvd d.factorial_pos (dvd_of_mul_left_eq _ hn.symm)
    have prod : N = weight m * (n : qbar) := by simp [N, hn]
    have rwtest : test d p m = p.coeff m.val * n / N := by
      rw [test, div_eq_div_iff (Nat.cast_ne_zero.mpr (weight_ne m)) hN, prod,
        mul_assoc, mul_comm (n : qbar)]
    rw [rwtest]
    exact v.abv_div_le
      (v.abv_mul_le (v.abv_le_exp_logsAff hp m.val) (cast v n le)) N

end Trace

/-! ## Qualitative stability -/

variable {K : IntermediateField ℚ ℂ}

private abbrev ent (g : GL ι ℂ) : ι × ι → ℂ := fun i => g.val i.1 i.2

private lemma clear_inverse (p : MvPolynomial (ι × ι) K) :
    ∃ (n : ℕ) (q : MvPolynomial (ι × ι) K), ∀ g : GL ι ℂ,
      aeval (ent g) q = g.val.det ^ n * aeval (ent g⁻¹) p := by
  let Xmat : Matrix ι ι (MvPolynomial (ι × ι) K) := .of fun i j => X (i, j)
  have val (g : GL ι ℂ) : (aeval (ent g)).mapMatrix Xmat = g.val :=
    Matrix.ext fun i j => aeval_X (ent g) (i, j)
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by simp⟩
  | add p p' hp hp' =>
    obtain ⟨n,q,h⟩ := hp
    obtain ⟨n',q',h'⟩ := hp'
    refine ⟨n+n', q * Xmat.det ^ n' + q' * Xmat.det ^ n, fun g => ?_⟩
    simp only [map_add, map_mul, map_pow, AlgHom.map_det, val, h, h', pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨n,q,h⟩ := hp
    refine ⟨n+1, q * Xmat.adjugate i.1 i.2, fun g => ?_⟩
    have adj : (aeval (ent g)).mapMatrix Xmat.adjugate = g.val.det • g⁻¹.val := by
      rw [AlgHom.map_adjugate, val]
      simpa [mul_assoc] using congrArg (· * g⁻¹.val) (adjugate_mul g.val)
    have adj' : aeval (ent g) (Xmat.adjugate i.1 i.2) = g.val.det * ent g⁻¹ i :=
      congrArg (fun M => M i.1 i.2) adj
    rw [map_mul, h, map_mul, adj', aeval_X, pow_succ]
    exact mul_mul_mul_comm ..

variable [NumberField K]

/-- Turn a polynomial vanishing test into a reading vanishing test. -/
private lemma realize (p : MvPolynomial (ι × ι) K) :
    ∃ (d : ℕ) (f : Mon (ι × ι) d → qbar) (e : Mon (ι × ι) d → ℤ),
      (∀ m, (f m : ℂ) ∈ K) ∧ ∀ g : GL ι ℂ,
        (reading (rho d g) f e = 0 ↔ aeval (ent g) p = 0) := by
  obtain ⟨n, q, hq⟩ := clear_inverse p
  let ιK := (IntermediateField.inclusion (show K ≤ qbar from le_algebraicClosure _ _ _)).toRingHom
  let r := MvPolynomial.map ιK q
  refine ⟨_, Trace.test r.totalDegree r, Trace.seed ι r.totalDegree,
    Trace.test_mem K _ (fun m => ?_), fun g => ?_⟩
  · unfold r
    rw [coeff_map_apply]
    exact (q.coeff m).property
  · have val : aeval (ent g⁻¹) r = aeval (ent g⁻¹) q :=
      eval₂Hom_map_hom ιK _ (algebraMap qbar ℂ) _
    rw [Trace.reading_seed _ le_rfl, show (fun i => g⁻¹.val i.1 i.2) = ent g⁻¹ from rfl,
      val, hq, inv_inv, mul_eq_zero_iff_left (pow_ne_zero n (g⁻¹).det_ne_zero)]

open MixedTate.Kalman

/-- Qualitative transfer. `rigid_exact` gives the stability of the vanishing
of any reading. The realization above expresses the vanishing of any polynomial
as the vanishing of a reading in a suitable degree, uniformly on the group. -/
theorem DQual.assemblyStep (h : DRigid) : DQual := by
  intro K _ ι _ _ V hv hc q hq p φ σ
  obtain ⟨d, f, e, hf, van⟩ := realize q
  have gal_eq (n : ℕ) [NeZero n] :
      (GeneralLinearGroup.map (ZHat.mod n)).comp ((rho d).comp V.gal)
      = (rho d).comp (V.galMod n) :=
    MonoidHom.ext fun _ => map_rho ..
  apply (van _).mp
  rw [map_mul, ← map_rho]
  exact rigid_exact p _ ((rho d).comp V.gal)
    (by simpa only [gal_eq] using h K ι V hv hc d p)
    f hf e ((van V.P).mpr hq) φ σ

/-! ## Quantitative estimate

We pick the parameters of the test for evaluating a polynomial of degree ≤ J and
coefficient field degree ≤ 2^J: d is J rounded up, s is a large power of d+2.
Thus s dominates the threshold to use the amplified lower bound, the dimension
cost associated to recovery of the evaluation (monomial count), the log of the
joint field degree (including base field), and the factorial loss above. Finally
rewrite the precision at scale s as a linear hybrid bound.
-/

omit [DecidableEq ι] [NumberField K] in
private lemma exponent (b c : ℕ) :
    ∃ a : ℕ, ∀ d : ℕ,
      let s := (d+2)^a
      (d+2)^c ≤ s ∧ Fintype.card (Mon (ι × ι) d) ^ 2 ≤ s ∧
      b * 2 ^ d ≤ 2 ^ s ∧ (d+2)^2 ≤ s := by
  refine ⟨c + Fintype.card (ι × ι) * 2 + b + 2, fun d => ?_⟩
  intro s
  refine ⟨Nat.pow_le_pow_right (by omega) (by omega), ?_, ?_,
    Nat.pow_le_pow_right (by omega) (by omega)⟩
  · refine (Nat.pow_le_pow_left (Mon.card_le ..) 2).trans ?_
    rw [← pow_mul]
    unfold s
    gcongr <;> omega
  · calc
      _ ≤ 2 ^ b * 2 ^ d := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ ≤ _ := by
        rw [← pow_add]
        apply Nat.pow_le_pow_right (by omega)
        calc
          _ ≤ (b+1) * (d+2) := by nlinarith
          _ ≤ (d+2)^b * (d+2) := Nat.mul_le_mul_right _
            (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by omega) b))
          _ ≤ s := by
            rw [← pow_succ]
            exact Nat.pow_le_pow_right (by omega) (by omega)

omit [Fintype ι] [DecidableEq ι] in
private lemma field_budget (p : MvPolynomial (ι × ι) qbar) :
    ∃ L : IntermediateField ℚ ℂ,
      NumberField L ∧ K ≤ L ∧
      Module.finrank ℚ L ≤ Module.finrank ℚ K * jointDegree p.coeff ∧
      (∀ m, algebraMap qbar ℂ (p.coeff m) ∈ L) := by
  let x m := algebraMap qbar ℂ (p.coeff m)
  have eq : jointDegree x = jointDegree p.coeff := jointDegree_map _ _
  have : NumberField (jointField x) :=
    jointDegree_pos_iff.mp (eq.symm ▸ jointDegree_pos (AddMonoidAlgebra.coeff p).finite_range)
  refine ⟨K ⊔ jointField x, ?_, le_sup_left, ?_,
    fun m => (le_sup_right (a := K)) (mem_jointField x m)⟩
  · exact @NumberField.mk _ _ _ inferInstance
  · rw [← eq]
    exact IntermediateField.finrank_sup_le _ _

private lemma precision_budget (a : ℕ) :
    ∃ C : ℝ, ∀ (J : ℝ), 2 ≤ J →
      let s := (⌈J⌉₊+2)^a
      precision s * s ≤ log 2 * 2 ^ (J ^ C) := by
  simp -zeta only [precision_def]
  have hn : 1 ≤ (30000 : ℕ) := by decide
  generalize 30000 = n at *
  refine ⟨↑(3 + 3*a*n : ℕ), fun J hJ => ?_⟩
  intro s
  rw [Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
  have j0 : 0 ≤ J := by linarith
  have u : 1 ≤ (s : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have bound : (s : ℝ) ≤ J ^ (3*a) := by
    rw [pow_mul]
    unfold s
    push_cast
    apply pow_le_pow_left₀ (by positivity)
    have : 2^2 ≤ J^2 := by gcongr
    nlinarith [Nat.ceil_lt_add_one j0]
  have l : (1/2:ℝ) ≤ log 2 :=
    (show (1/2:ℝ) = 1 - 2⁻¹ by norm_num).trans_le (Real.one_sub_inv_le_log_of_pos (by norm_num))
  have L : (s : ℝ) ≤ log 2 * exp (2*s) :=
    calc
      (s : ℝ) ≤ (1/2) * exp (2*s) := by linarith [Real.add_one_le_exp (2*s)]
      _ ≤ _ := mul_le_mul_of_nonneg_right l (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left L (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  apply Real.exp_le_exp.mpr
  rw [pow_add, pow_mul _ (3*a), ← mul_assoc]
  have w : (3:ℝ) ≤ log 2 * J^3 :=
    (show (3:ℝ) ≤ (1/2) * 2^3 by norm_num).trans (by gcongr)
  have v : (s : ℝ) ≤ (s : ℝ)^n := le_self_pow₀ u (by omega)
  calc
    _ ≤ 3 * (s : ℝ)^n := by linarith
    _ ≤ _ := mul_le_mul w (pow_le_pow_left₀ (by positivity) bound _) (by positivity)
      ((show (0:ℝ) ≤ 3 by norm_num).trans w)

/-- The entries of the inverse comparison matrix have a linear hybrid
measure whenever the vertex is ready with quantitative thresholds. -/
theorem DAmp.measure (h : DAmp) (V : Drive.Vertex K ι)
    (hv : V.Ready True) (hc : Continuous V.gal) :
    HasLinearHybridMeasure (fun i : ι × ι => V.P⁻¹.val i.1 i.2) := by
  obtain ⟨c, hc⟩ := h K ι V True hv hc
  obtain ⟨a, ha⟩ := exponent (ι := ι) (Module.finrank ℚ K) c
  obtain ⟨C, hC⟩ := precision_budget a
  refine ⟨C, fun J hJ p hp hj hne => ?_⟩
  let d := ⌈J⌉₊
  let s := (d+2)^a
  have jd : J ≤ d := Nat.le_ceil _
  have hdeg : p.totalDegree ≤ d := Nat.cast_le.mp (hp.trans jd)
  have hfield : jointDegree p.coeff ≤ 2 ^ d := by
    have : (jointDegree p.coeff : ℝ) ≤ 2 ^ d := hj.trans (by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) jd)
    exact_mod_cast this
  obtain ⟨hcost, hdim, hcap, hs⟩ := ha d
  have hds : d^2 ≤ s := (Nat.pow_le_pow_left (Nat.le_add_right ..) _).trans hs
  obtain ⟨L, hL, kle, ldeg, mem⟩ := field_budget (K := K) p
  let H := 1 + affineHeight p.coeff
  have hH : 1 ≤ H := le_add_of_nonneg_right (affineHeight_nonneg _)
  have s1 : (1 : ℝ) ≤ s := by exact_mod_cast (Nat.one_le_pow _ _ (by omega)).trans hs

  have adm : Admissible s L (s * H) (Trace.test d p) (Trace.seed ι d) := by
    refine ⟨hdim, ldeg.trans ((Nat.mul_le_mul_left _ hfield).trans hcap),
      one_le_mul_of_one_le_of_one_le s1 hH, Trace.test_mem L p mem, ?_, fun m => ?_⟩
    · refine (Trace.height_test d p).trans ?_
      rw [add_comm, show H = 1 + _ from rfl, mul_add, mul_one]
      exact add_le_add (by exact_mod_cast hds) (le_mul_of_one_le_left (affineHeight_nonneg _) s1)
    · exact (Trace.norm_seed m).trans (pow_le_pow_right₀ (by norm_num) hds)

  obtain ⟨B, _, hB, lower⟩ := hc d s hcost
  rw [← Trace.reading_seed p hdeg] at hne ⊢
  refine le_trans ?_ (lower _ ((hB trivial).le.trans adm.height_ge) L kle _ _ adm hne).le
  rw [Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp, neg_mul, mul_neg,
    neg_le_neg_iff, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC J hJ) (zero_le_one.trans hH)

theorem DAmp.matrixField [HybridTransfer] (h : DAmp) (V : Drive.Vertex K ι)
    (hv : V.Ready True) (hc : Continuous V.gal) :
    LinearHybridDiophantineType (matrixField qbar V.P) := by
  rw [← matrixField_inv]
  exact (h.measure V hv hc).type_adjoin

end OAI.NumberTheory.Transcendence.LoopD

namespace OAI.NumberTheory.Transcendence.MixedTate

theorem CurveType.assemblyStep [Arith.HybridTransfer]
    (h : LoopD.DAmp) (hw : CurveDriveSpec) : CurveType := by
  intro α _ x hx
  obtain ⟨_, _, _, _, _, V, hv, hc, mem⟩ := hw α x hx
  exact h.matrixField V hv hc α x mem

end OAI.NumberTheory.Transcendence.MixedTate

end
end
end

-- OAI.NumberTheory.Transcendence.Shared.PolyAction.Rect
section

/-!
# Sum versus product monomial coordinates

Use row selections along the two embeddings to pass between joint and
rectangular degrees.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction.Rect

open Matrix
open scoped Kronecker

variable {I J K R : Type*}

open Classical in
def select (R : Type*) [Zero R] [One R] (f : I → J) : Matrix I J R :=
  (1 : Matrix J J R).submatrix f id

section
variable [Semiring R]

lemma select_apply [DecidableEq J] (f : I → J) (i j) :
    select R f i j = if f i = j then (1 : R) else 0 := by
  unfold select
  simp [Matrix.one_apply]

lemma select_mulVec [Fintype J] (f : I → J) (x : J → R) :
    select R f *ᵥ x = x ∘ f := by
  classical
  ext
  simp [mulVec, dotProduct, select_apply]

lemma select_mul_apply [Fintype J] (f : I → J) (A : Matrix J K R) (i k) :
    (select R f * A) i k = A (f i) k := by
  classical
  simp [Matrix.mul_apply, select_apply]

lemma mul_select_apply [Fintype I] (A : Matrix K I R) (f : I ↪ J) (k i) :
    (A * select R f) k (f i) = A k i := by
  classical
  simp [Matrix.mul_apply, select_apply]

lemma mul_select_notMem [Fintype I] (A : Matrix K I R) (f : I → J) (k)
    {j} (hj : j ∉ Set.range f) :
    (A * select R f) k j = 0 := by
  classical
  simp [Matrix.mul_apply, select_apply, show ∀ i, f i ≠ j from fun i h => hj ⟨i,h⟩]

lemma map_select {S : Type*} [Semiring S] (φ : R →+* S) (f : I → J) :
    (select R f).map φ = select S f := by
  classical
  ext
  simp [select_apply, apply_ite φ]

lemma select_prod {L : Type*} (f : I → J) (g : K → L) :
    select R (Prod.map f g) = select R f ⊗ₖ select R g := by
  classical
  ext ⟨i,k⟩ ⟨j,l⟩
  simp [select_apply, ← ite_and, and_comm]

lemma select_id [DecidableEq I] :
    select R (id : I → I) = 1 := by
  ext
  simp [select_apply, Matrix.one_apply]

end

variable {σ τ : Type*} [Fintype σ] [Fintype τ] {a b d : ℕ}

lemma degree_sumElim (m : σ →₀ ℕ) (n : τ →₀ ℕ) :
    (m.sumElim n).degree = m.degree + n.degree := by
  simp [Finsupp.degree_eq_sum, Fintype.sum_sum_type]

/-- Embed rectangular indices into joint degree indices. -/
def fuse (h : a+b ≤ d) : Mon σ a × Mon τ b ↪ Mon (σ ⊕ τ) d where
  toFun mn := ⟨mn.1.val.sumElim mn.2.val, by
    rw [degree_sumElim]
    exact (add_le_add mn.1.le mn.2.le).trans h⟩
  inj' := by
    intro p q e
    have : (p.1.val, p.2.val) = (q.1.val, q.2.val) :=
      Finsupp.sumFinsuppEquivProdFinsupp.symm.injective (congrArg Mon.val e)
    exact Prod.ext (Mon.ext (congrArg Prod.fst this)) (Mon.ext (congrArg Prod.snd this))

lemma degree_fuse (h : a+b ≤ d) (mn : Mon σ a × Mon τ b) :
    (fuse h mn).val.degree = mn.1.val.degree + mn.2.val.degree :=
  degree_sumElim _ _

/-- Embed joint degree indices into rectangular indices. -/
def split : Mon (σ ⊕ τ) d ↪ Mon σ d × Mon τ d where
  toFun m :=
    let p := Finsupp.sumFinsuppEquivProdFinsupp m.val
    have h : p.1.degree + p.2.degree ≤ d := by
      rw [← degree_sumElim, show p.1.sumElim p.2 = m.val from
        Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply _]
      exact m.le
    (⟨p.1, by omega⟩, ⟨p.2, by omega⟩)
  inj' := by
    intro m m' e
    apply Mon.ext
    exact Finsupp.sumFinsuppEquivProdFinsupp.injective
      (congrArg (Prod.map Mon.val Mon.val) e)

/-- Rectangular evaluation vector. -/
def ev [CommMonoid R] (a b : ℕ) (x : σ → R) (y : τ → R)
    (mn : Mon σ a × Mon τ b) : R :=
  evalVec a x mn.1 * evalVec b y mn.2

section
variable [CommSemiring R]

lemma select_fuse_evalVec (h : a+b ≤ d) (x : σ → R) (y : τ → R) :
    select R (fuse h) *ᵥ evalVec d (Sum.elim x y) = ev a b x y := by
  rw [select_mulVec]
  ext
  simp [fuse, ev, evalVec_prod, Fintype.prod_sum_type]
  rfl

lemma select_split_ev (x : σ → R) (y : τ → R) :
    select R split *ᵥ ev d d x y = evalVec d (Sum.elim x y) := by
  rw [select_mulVec]
  ext
  simp [Rect.split, ev, evalVec_prod, Fintype.prod_sum_type]

lemma affMat_one_mulVec_ev [DecidableEq τ]
    (M : Matrix σ σ R) (c : σ → R) (x : σ → R) (y : τ → R) :
    (affMat a M c ⊗ₖ (1 : Matrix (Mon τ b) _ R)) *ᵥ ev a b x y =
    ev a b (M *ᵥ x + c) y := by
  ext ⟨m,n⟩
  rw [ev, ← affMat_mulVec_evalVec]
  simp [mulVec, dotProduct, ev, Fintype.sum_prod_type, Matrix.one_apply,
    Finset.sum_mul, mul_assoc]

end

lemma ev_ext [Field K] [Infinite K] {A B : Matrix I (Mon σ a × Mon τ b) K}
    (h : ∀ x y, A *ᵥ ev a b x y = B *ᵥ ev a b x y) : A = B := by
  classical
  have : A * select K (fuse le_rfl) = B * select K (fuse le_rfl) := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext_on (span_evalVec (a+b))
    rintro _ ⟨x, rfl⟩
    rw [← Sum.elim_comp_inl_inr x]
    simp only [Matrix.toLin'_apply, ← mulVec_mulVec, select_fuse_evalVec]
    exact h _ _
  ext
  rw [← mul_select_apply A (fuse le_rfl), this, mul_select_apply]

end OAI.NumberTheory.Transcendence.PolyAction.Rect

end
end
end
