import Conjectures.Goldbach.OaiDec12B19Schanuel.Part048SumTransfer
import Mathlib.Algebra.Group.ForwardDiff
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part005SmallDivisors
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part038CauchyBounds
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part054MomentFlags
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part065ScalarGenerators
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part069BranchCovariance
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part082MarkingComparison
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part094LaurentTruncation
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part104TransportAvailabilityProof

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds.FourierBlocks
section

/-!
# Fourier blocks for shear operators

The Fourier components vanish on sufficiently high finite differences in the radical
coordinates. The bounds for the remaining components are independent of the number of
labels.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds.FourierTruncation

open OAI.LinearAlgebra.Matrix (truncatedMul translateJet truncatedMul_apply)

open OAI.Analysis.Fourier

open FourierFrames OAI.NumberTheory.Transcendence.Schanuel Matrix PowerSeries
open Polylogarithm (Shape)
open scoped Kronecker

variable {N : ℕ} [NeZero N] {s : Shape} {c : s.Code} {q : s.Q}
variable {Y J : Type} [DecidableEq Y] [Fintype Y] [DecidableEq J] [Fintype J]
variable {ζ : ℂ}

/-! ## Differences -/

private def tap (n : ℕ) (b : ZMod N) : ZMod N → ZMod N :=
  Radicals.cyclicDifference^[n] (fun t => Pi.single t 1) b

private lemma tap_dot (n) (b : ZMod N) (j : ZMod N → ZMod N) :
    tap n b ⬝ᵥ j = Radicals.cyclicDifference^[n] j b := by
  induction n generalizing b with
  | zero => simp [tap]
  | succ n ih =>
    have step : tap (n+1) b = tap n (b+1) - tap n b := by
      rw [tap, Function.iterate_succ_apply']
      rfl
    rw [step, sub_dotProduct, ih, ih, Function.iterate_succ_apply']
    rfl

/-- A surviving shear frequency has vanishing high differences sheetwise. -/
lemma diff_eq_zero {play : GL s.Wire (ZMod N) →* Equiv.Perm Y}
    (hζ : IsPrimitiveRoot ζ N)
    {j : s.Sheet c q (ZMod N) → ZMod N}
    (h : spectralProjector ζ (sheetAction play c q) j ≠ 0)
    (a : s.active c q) :
    Radicals.cyclicDifference^[s.R] (fun b => j (a,b)) = 0 := by
  funext b
  rw [← tap_dot]
  let δ : s.Sheet c q (ZMod N) → ZMod N :=
    fun e => if e.1 = a then tap s.R b e.2 else 0
  have hg : s.G c q δ = 1 := by
    apply s.G_eq_one_of_moments
    intro a' k hk
    by_cases h : a' = a
    · simp only [δ, ite_eq_left h]
      change tap s.R b ⬝ᵥ (fun x => x^k) = 0
      rw [tap_dot]
      exact congrFun (fwdDiff_iter_pow_eq_zero_of_lt hk) b
    · simp [δ, h]
  have hp : sheetAction play c q δ = 1 := by rw [sheetAction, hg, map_one]
  have hz : j ⬝ᵥ δ = 0 := by
    by_contra hn
    exact h (spectralProjector_eq_zero hζ (sheetAction_add play c q) hp hn)
  rw [dotProduct_comm, dotProduct, Fintype.sum_prod_type] at hz
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)] at hz
  · simpa only [δ, ite_true, Pi.zero_apply, dotProduct] using hz
  · intro a' _ h
    simp [δ, h]

/-! ## Signed frequencies -/

def freq (rev : Bool) (j : ZMod N) : ℤ := if rev then -(j.val : ℤ) else j.val

lemma freq_lt (rev) (j : ZMod N) : (freq rev j).natAbs < N := by
  unfold freq
  split
  · rw [Int.natAbs_neg, Int.natAbs_natCast]
    exact j.val_lt
  · rw [Int.natAbs_natCast]
    exact j.val_lt

lemma diff_freq {j : ZMod N → ZMod N} {n} (h : Radicals.cyclicDifference^[n] j = 0) (rev) :
    Radicals.cyclicDifference^[n] (fun b => (freq rev (j b) : ZMod N)) = 0 := by
  cases rev
  · simpa [freq] using h
  · have : (fun b => (freq true (j b) : ZMod N)) = (-1 : ZMod N) • j := by
      ext b
      simp [freq]
    rw [this]
    exact (fwdDiff_iter_const_smul 1 (-1 : ZMod N) j n).trans
      (show (-1 : ZMod N) • Radicals.cyclicDifference^[n] j = 0 by rw [h, smul_zero])

/-! ## Static beam charge -/

/-- Loose setup fee. -/
def beamCost (J : Type) [Fintype J] (N : ℕ) : ℝ :=
  Fintype.card J + (N : ℝ) ^ Fintype.card J

omit [NeZero N] [DecidableEq J] in
lemma beamCost_nonneg : 0 ≤ beamCost J N := by
  unfold beamCost
  positivity

lemma pays_beam (v : Places.Place) {b : ℝ} (ha : v.a ≤ b) (hb : |v.log N| ≤ b)
    (hζ : IsPrimitiveRoot ζ N) (P : (J → ZMod N) → Equiv.Perm Y) (j) :
    MatrixHeight.LocalBound v (b * beamCost J N) (spectralProjector ζ P j) := by
  have term (d : J → ZMod N) :
      MatrixHeight.LocalBound v (0 + 0) ((ζ ^ (-(j ⬝ᵥ d)).val) • (P d).pmat ℂ) :=
    MatrixHeight.LocalBound.smul (MatrixHeight.LocalBound.permMatrix (P d)⁻¹)
      (by rw [map_pow, Radicals.abs_primitive hζ, one_pow, Real.exp_zero])
  have norm : v.abv (Fintype.card (J → ZMod N) : ℂ)⁻¹ ≤ Real.exp (b * Fintype.card J) := by
    apply (v.abv_le_exp_log _).trans
    rw [Real.exp_le_exp, v.log_inv, Fintype.card_fun, ZMod.card, Nat.cast_pow, v.log_pow,
      ← mul_neg, mul_comm b]
    exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hb) (Nat.cast_nonneg _)
  apply ((MatrixHeight.LocalBound.sum fun d _ => term d).smul norm).mono
  rw [beamCost, mul_add, add_zero, add_zero, Finset.card_univ, Fintype.card_fun, ZMod.card,
    Nat.cast_pow, mul_comm b (_ ^ _)]
  gcongr
  · exact v.a_nonneg
  · exact Real.log_le_self (by positivity)

/-! ## Cell decomposition -/

variable {D : ℕ}

abbrev Block (D : ℕ) (Y : Type) := Matrix (Fin D × Y) (Fin D × Y) ℂ

/-- Install one label-matrix at one pair of modes. -/
def tile (i l : Fin D) (A : Matrix Y Y ℂ) : Block D Y :=
  single i l (1 : ℂ) ⊗ₖ A

omit [DecidableEq Y] [Fintype Y] in
lemma tile_zero (i l : Fin D) : tile i l (0 : Matrix Y Y ℂ) = 0 := by simp [tile]

omit [DecidableEq Y] [Fintype Y] in
lemma map_tile (σ : ℂ →+* ℂ) (i l : Fin D) (A : Matrix Y Y ℂ) :
    (tile i l A).map σ = tile i l (A.map σ) := by
  ext
  simp [tile, single, apply_ite σ]

lemma pays_tile {v : Places.Place} {b : ℝ} {A : Matrix Y Y ℂ} (h : MatrixHeight.LocalBound v b A) (i l : Fin D) :
    MatrixHeight.LocalBound v b (tile i l A) := by
  have hs : MatrixHeight.LocalBound v 0 (single i l (1 : ℂ)) := by
    cases v with
    | arch σ => simp [MatrixHeight.LocalBound, Matrix.l2_opNorm_single]
    | fin w =>
      intro i' l'
      by_cases e : i = i' ∧ l = l' <;> simp [single, e]
  simpa only [tile, zero_add] using hs.kronecker h

/-- Keep a single mode-mode cell of a matrix. -/
def cell (i l : Fin D) (A : Block D Y) : Block D Y :=
  Matrix.of fun x y => if i = x.1 ∧ l = y.1 then A x y else 0

omit [DecidableEq Y] [Fintype Y] in
lemma sum_cell (A : Block D Y) : ∑ i, ∑ l, cell i l A = A := by
  ext
  simp [cell, Matrix.sum_apply, ite_and]

omit [Fintype Y] in
lemma cell_shift (i l : Fin D) (x : ℂ) :
    cell i l (translateJet Y D x) =
      ((l.val.choose i.val : ℂ) * x^(l.val - i.val)) • tile i l 1 := by
  ext a b
  by_cases h : i = a.1 ∧ l = b.1
  · obtain ⟨rfl,rfl⟩ := h
    simp [cell, translateJet, MumfordTate.L.shiftMatrix, tile]
  · simp [cell, tile, single, h]

/-- Toe of a cord, possibly inverted variables. -/
def cordToe (D : ℕ) (ζ : ℂ) (P : (J → ZMod N) → Equiv.Perm Y)
    (rev : Bool) (v : J → ℂ⟦X⟧ˣ) : Block D Y :=
  truncatedMul D (characterMatrix ζ P (fun t => if rev then (v t).val⁻¹ else (v t).val))

def amplitude (rev : Bool) (v : J → ℂ⟦X⟧ˣ) (j : J → ZMod N) (n : ℕ) : ℂ :=
  coeff n (∏ t, v t ^ freq rev (j t)).val

omit [NeZero N] in
private lemma val_freq (rev : Bool) (u : ℂ⟦X⟧ˣ) (j : ZMod N) :
    (u ^ freq rev j).val = (if rev then u.val⁻¹ else u.val) ^ j.val := by
  have hv : u.val⁻¹ = (u⁻¹).val := by
    exact left_inv_eq_right_inv
      (PowerSeries.inv_mul_cancel _ (u.isUnit.map constantCoeff).ne_zero) u.val_inv
  unfold freq
  split
  · rw [zpow_neg u, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, hv]
  · rw [zpow_natCast, Units.val_pow_eq_pow_val]

omit [Fintype Y] in
lemma cell_cordToe (ζ : ℂ) (P : (J → ZMod N) → Equiv.Perm Y)
    (rev : Bool) (v : J → ℂ⟦X⟧ˣ) (i l : Fin D) :
    cell i l (cordToe D ζ P rev v) =
      if l.val ≤ i.val then ∑ j, amplitude rev v j (i.val - l.val) • tile i l (spectralProjector ζ P j)
      else 0 := by
  ext a b
  by_cases h : i = a.1 ∧ l = b.1
  · obtain ⟨rfl,rfl⟩ := h
    simp only [cell, of_apply, and_self, ite_true, cordToe, truncatedMul_apply]
    split
    · simp only [characterMatrix, Matrix.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      cases rev <;> simp [coeff_mul_C, tile, amplitude, val_freq]
    · rfl
  · simp only [cell, of_apply, ite_eq_right h]
    split
    · simp [Matrix.sum_apply, tile, single, h]
    · rfl

end OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds.FourierTruncation

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds.FourierFrameBounds
section

/-!
# Height bounds for the Fourier frame operators

Assemble scalar bounds into a matrix bound in both frame directions. For `D` modes and
scale `k`, the bound has a constant term and a term of order `k² D`.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open OAI.LinearAlgebra.Matrix (translateJet truncatedMul_mul translateJet_add)

open OAI.Analysis.Fourier
namespace HeightBounds.FourierTruncation

open OAI.NumberTheory.Transcendence.Schanuel Calibration Places Matrix PowerSeries FourierFrames
open Polylogarithm (Shape)

section

variable {m : HeightBudget} {Y J : Type}
variable [Fintype Y] [DecidableEq Y] [Fintype J] [DecidableEq J]
variable {k K : ℝ} {N D : ℕ} [NeZero N]

/-- Diagonal cost tape. -/
private def Cover (m : HeightBudget) (f : Shot → ComplexMatrix Y) (cost : ℝ) : Prop :=
  UniformBound m f 0 cost cost

variable {f g : Shot → ComplexMatrix Y} {C E : ℝ}

private lemma Cover.zero : Cover m (fun _ => (0 : ComplexMatrix Y)) C := UniformBound.zero

private lemma Cover.mono (h : Cover m f C) (le : C ≤ E) : Cover m f E :=
  UniformBound.mono h le_rfl le le

private lemma Cover.congr (h : Cover m f C) (eq : ∀ S, f S = g S) :
    Cover m g C :=
  (funext eq) ▸ h

private lemma Cover.mul (h : Cover m f C) (hg : Cover m g E) :
    Cover m (fun S => f S * g S) (C + E) := by
  simpa only [Cover, add_zero] using UniformBound.mul h hg

private lemma Cover.smul (h : Cover m f C) {g : Shot → ℂ} (hg : ScalarBound m g 0 E E) :
    Cover m (fun S => g S • f S) (E + C) := by
  simpa only [Cover, add_zero] using UniformBound.smul h hg

private lemma Cover.sum {ι : Type} [Fintype ι] {p : ι → Shot → ComplexMatrix Y}
    (h : ∀ i, Cover m (p i) C) :
    Cover m (fun S => ∑ i, p i S) (C + Fintype.card ι) :=
  (UniformBound.sum fun i (_ : i ∈ Finset.univ) => h i).mono le_rfl (by simp) (by simp)

private lemma cover_of_cells {f : Shot → Block D Y}
    (h : ∀ i l, Cover m (fun S => cell i l (f S)) C) :
    Cover m f (C + D + D) := by
  simpa only [Fintype.card_fin, sum_cell] using Cover.sum fun i => Cover.sum (h i)

/-! ## Static tiles -/

private lemma cover_tile (A : Matrix Y Y ℂ)
    (pay : ∀ v r b, m.env v r b → MatrixHeight.LocalBound v (b * C) A)
    (shot : ∀ S, m.good S → MatrixHeight.LocalBound S.v (cap m.k m.a * C) (A.map S.σ))
    (i l : Fin D) :
    Cover m (fun S => tile i l (A.map S.σ)) C := by
  apply UniformBound.atom le_rfl ((tile i l A).map Laurent.C)
  · intro S _ z _ _
    rw [Laurent.run_map_C, map_tile]
  · intro v r b h
    rw [HeightBudget.globalBound, affineBudget_diag, mul_zero, add_zero]
    exact Laurent.Pays.map_C (pays_tile (pay v r b h) ..)
  · intro S h
    rw [HeightBudget.localBound, affineBudget_diag, zero_div, sub_zero]
    exact pays_tile (shot S h) ..

private lemma cover_id (i l : Fin D) :
    Cover m (fun _ => tile i l (1 : Matrix Y Y ℂ)) 0 := by
  have unit (S : Shot) : (1 : Matrix Y Y ℂ).map S.σ = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  have h := cover_tile (m := m) (C := 0) (1 : Matrix Y Y ℂ)
    (fun _ _ _ _ => by rw [mul_zero]; exact .one)
    (fun _ _ => by rw [mul_zero, unit]; exact .one) i l
  simpa only [unit] using h

private structure Anchor (m : HeightBudget) (N : ℕ) (ζ : ℂ) : Prop where
  prim : IsPrimitiveRoot ζ N
  log_le : ∀ v r b, m.env v r b → |v.log N| ≤ b

variable {ζ : ℂ}

private lemma cover_beam (h : Anchor m N ζ)
    (P : (J → ZMod N) → Equiv.Perm Y) (j) (i l : Fin D) :
    Cover m (fun S => tile i l (spectralProjector (S.σ ζ) P j)) (beamCost J N) := by
  simp_rw [← map_spectralProjector]
  apply cover_tile
  · intro v r b e
    exact pays_beam v ((m.sound e).2.2.trans (m.sound e).2.1) (h.log_le _ _ _ e) h.prim ..
  · intro S g
    rw [map_spectralProjector]
    have e := m.shot g
    have hn : |S.v.log N| ≤ cap m.k m.a := by
      have := h.log_le _ _ _ e
      rw [Place.log]
      rwa [Place.log, ← S.map_abv, map_natCast] at this
    exact pays_beam _ (S.map_a.trans_le ((m.sound e).2.2.trans (m.sound e).2.1)) hn
      (h.prim.map_of_injective S.σ.injective) ..

/-! ## Cords -/

private lemma rider_mono {a b : ℕ} (h : a ≤ b) :
    riderCost k K a ≤ riderCost k K b := by
  unfold riderCost
  gcongr

/-- Surcharge in covering a cord: besides beam cost, pay the frequency sum. -/
private def setup (J : Type) [Fintype J] [DecidableEq J] (N : ℕ) [NeZero N] : ℝ :=
  beamCost J N + Fintype.card (J → ZMod N)

private lemma setup_nonneg : 0 ≤ setup J N := add_nonneg beamCost_nonneg (by positivity)

/-- Cover cost for a cord (before surcharge), and, in fact, for a shift.
The extra D's pay for the two mode sums and the binomial coefficient. -/
private def fare (k K : ℝ) (D : ℕ) : ℝ := riderCost k K D + D + D + D

-- Frequencies with zero beam can be ignored. Universality across shots
-- matters here; we support pruning on frequencies *known* irrelevant
-- shot-independently.
private lemma cover_cord (h : Anchor m N ζ)
    (rev : Bool) (P : (J → ZMod N) → Equiv.Perm Y) (v : Shot → J → ℂ⟦X⟧ˣ)
    (low : ∀ j, spectralProjector ζ P j ≠ 0 → ∀ n, ScalarBound m (fun S => amplitude rev (v S) j n)
      0 (riderCost k K n) (riderCost k K n)) :
    Cover m (fun S => cordToe D (S.σ ζ) P rev (v S)) (fare k K D + setup J N) := by
  refine (cover_of_cells
    (C := riderCost k K D + beamCost J N + Fintype.card (J → ZMod N)) ?_).mono ?_
  · intro i l
    by_cases il : l.val ≤ i.val
    · simp only [cell_cordToe, ite_eq_left il]
      apply Cover.sum
      intro j
      by_cases hz : spectralProjector ζ P j = 0
      · apply Cover.zero.congr
        intro S
        rw [← map_spectralProjector, hz, Matrix.map_zero _ (map_zero _), tile_zero, smul_zero]
      exact ((cover_beam h P j i l).smul (low j hz _)).mono
        (add_le_add (rider_mono (by omega)) le_rfl)
    · simp only [cell_cordToe, ite_eq_right il]
      exact Cover.zero
  · unfold fare setup
    linarith only [Nat.cast_nonneg (α := ℝ) D]

/-! ## Shifts -/

-- The binomial tapes: just use Pascal addition to certify
-- all coefficients in a row at cost the row index.
private lemma strip_choose (n i : ℕ) :
    ScalarBound m (fun _ => (n.choose i : ℂ)) 0 n n := by
  induction n generalizing i with
  | zero =>
    cases i
    · simpa using ScalarBound.one (m := m)
    · simp only [Nat.choose_zero_succ, Nat.cast_zero]
      exact ScalarBound.zero
  | succ n ih =>
    cases i with
    | zero =>
      simp only [Nat.choose_zero_right, Nat.cast_one]
      exact ScalarBound.one.mono le_rfl (by positivity) (by positivity)
    | succ i =>
      rw [Nat.choose_succ_succ, Nat.cast_add, Nat.cast_succ]
      exact ((ih i).add (ih (i + 1))).mono le_rfl le_rfl (by simp)

private lemma cover_shift (x : Shot → ℂ)
    (paid : ∀ n, ScalarBound m (fun S => x S ^ n) 0 (riderCost k K n) (riderCost k K n)) :
    Cover m (fun S => translateJet Y D (x S)) (fare k K D) := by
  apply cover_of_cells
  intro i l
  simp only [cell_shift]
  have c := strip_choose (m := m) l.val i.val
  have scalar := c.mul (paid (l.val - i.val))
  rw [add_zero] at scalar
  apply ((cover_id i l).smul scalar).mono
  rw [add_zero, add_comm]
  exact add_le_add (rider_mono (by omega)) (by exact_mod_cast l.isLt.le)

private lemma strip_neg_pow (x : Shot → ℂ) (n : ℕ)
    (h : ScalarBound m (fun S => x S ^ n) 0 C C) :
    ScalarBound m (fun S => (-x S) ^ n) 0 C C := by
  rcases Nat.even_or_odd n with p | p
  · simpa only [p.neg_pow] using h
  · simp only [p.neg_pow]
    exact h.neg

/-! ## Gates -/

variable {s : Shape} {c : s.Code} {q : s.Q}
variable (play : GL s.Wire (ZMod N) →* Equiv.Perm Y)
variable {a b : Shot → EndpointSeries s c q N}

-- For the shear cord, cancellations require a difference hypothesis:
-- satisfied precisely as needed, by the Beam observation on relevance!
private lemma cover_w (h : Anchor m N ζ) (r : Rider m k K a) (rev : Bool) :
    Cover m (fun S => cordToe D (S.σ ζ) (sheetAction play c q) rev (a S).w)
      (fare k K D + setup (s.Sheet c q (ZMod N)) N) :=
  cover_cord h _ _ _ fun j nz n =>
    r.w n (fun i => freq rev (j i)) (fun _ => freq_lt ..)
      (fun a => diff_freq (diff_eq_zero h.prim nz a) rev)

private lemma cover_v (h : Anchor m N ζ) (r : Rider m k K a) (rev : Bool) :
    Cover m (fun S => cordToe D (S.σ ζ) (translationAction play q) rev (fun _ => (a S).v q))
      (fare k K D + setup Unit N) :=
  cover_cord h _ _ _ fun j _ n => by
    simpa [amplitude] using r.v n _ (freq_lt rev (j ()))

private def seed (K : ℝ) (c : s.Code) (q : s.Q) (N : ℕ) [NeZero N] : ℝ :=
  6 * K + 2 * (setup Unit N + setup (s.Sheet c q (ZMod N)) N)

private lemma seed_nonneg (hK : 0 ≤ K) : 0 ≤ seed K c q N := add_nonneg (mul_nonneg (by norm_num) hK)

    (mul_nonneg (by norm_num) (add_nonneg setup_nonneg setup_nonneg))

-- A gate composes six tapes:
-- undo frame (two cords), shift to origin, shift to destination,
-- new frame (two cords). Hence we can conform with a quota,
-- with gate seed 6*K + surcharges for both frames.
private lemma cover_gate (h : Anchor m N ζ) (hk : 1 ≤ k)
    (ra : Rider m k K a) (rb : Rider m k K b) :
    Cover m (fun S => transitionMatrix D play (S.σ ζ) (a S) (b S)) (quota k (seed K c q N) D) := by
  have frame := (cover_w (D := D) play h rb false).mul (cover_v play h rb false)
  have undo := (cover_v (D := D) play h ra true).mul (cover_w play h ra true)
  have x := cover_shift (Y := Y) (D := D) _ rb.x
  have y := cover_shift (Y := Y) (D := D) (fun S => -(a S).x) fun n => strip_neg_pow _ _ (ra.x n)
  simp_rw [transitionMatrix, frameMatrix, frameMatrixInv, truncatedMul_mul, sub_eq_add_neg, translateJet_add]
  apply ((frame.mul (x.mul y)).mul undo).mono
  unfold quota seed fare riderCost
  have nd : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  linarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ hk (n := 2)) nd, nd]

private def path (rev : Bool) {Y : Type} [Fintype Y] [DecidableEq Y]
    (G : GL Y ℂ) : Matrix Y Y ℂ := (if rev then G⁻¹ else G).val

-- The return direction is identical: swap the stays.
private lemma cover_port {rev : Bool} (h : Anchor m N ζ) (hk : 1 ≤ k)
    (a b : Shot → EndpointRoots s c q N)
    (ra : Rider m k K (fun S => (a S).expand (S.σ ζ)))
    (rb : Rider m k K (fun S => (b S).expand (S.σ ζ))) :
    Cover m (fun S => path rev (rootTransport D play (S.σ ζ) (a S) (b S))) (quota k (seed K c q N) D) := by
  have prim (S : Shot) := h.prim.map_of_injective S.σ.injective
  cases rev
  · exact (cover_gate play h hk ra rb).congr fun S =>
      (rootTransport_val D play (prim S) ..).symm
  · exact (cover_gate play h hk rb ra).congr fun S => by
      rw [path, ite_eq_left rfl, rootTransport_inv D play (prim S), rootTransport_val D play (prim S)]

end

/-! ## Fueled itinerary leg -/

section

open TorusPaths Filter LocalWeights

variable {p n L N : ℕ} [Fact p.Prime]
variable {d : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet d.clock z t tc L} {B : Base P}
variable {A : Preset B} {arc : Bool}
variable {r : PolylogEncodingShape P.h P.sel} {e : PathStep (ThetaLimit n)}

private lemma anchor_market {i : ℕ} (M : Marks A i N) (arc : Bool) (interval : ℝ) :
    Anchor (heightBudget M arc interval) N M.ζ where
  prim := M.ζ_prim
  log_le := by
    intro v r b env
    change Envelope .. at env
    exact env.logN.trans env.le

variable [HasFullValueGroup] [StateSpace.Facts] [Fact L.Prime]
variable {d' : ℕ} {stage : MeasurementStage (P.job d')} {u : LocalPriceExtension p}

-- For a fueled leg, ScalarFrameBound provides riders with the *same* K
-- (for both endpoints and all modes). Surcharges don't vary with cloud
-- index either, so these tapes supply clips of exactly the quota form.
private lemma offered (scalar : ScalarFrameBound) (rev : Bool)
    (l : SimultaneousMarking A stage u) (v : PermutationRepresentation stage L r.shape) (w : WidthProfile)
    {code : ℕ → r.shape.Code}
    (fuel : ∀ᶠ i in d.U, Fueled r (code i) e arc (d.clock.k i) d.clock.a) :
    ∀ᶠ i in d.U, Offered (heightBudget (l.mark i) arc stage.s) w i
      (Y := v.productRack w i) (fun b S => path rev (l.port r v w code e arc S i b)) := by
  filter_upwards [scalar A stage.s stage.s_mem r e arc, fuel] with i hi h
  obtain ⟨K, hK, hr⟩ := hi _ (l.mark i) (code i) h
  refine ⟨seed K (code i) (e.dir .v .w) (stage.rootsOfUnityOrder L i), seed_nonneg hK, ?_⟩
  intro b cut hcut
  have cover := cover_port (rev := rev) (D := w.width i b) (v.act i b)
    (anchor_market (l.mark i) arc stage.s) (d.clock.one_lt_k i).le _ _
    (hr _ (.inl rfl)) (hr _ (.inr rfl))
  exact UniformBound.clip cover cut

end
end HeightBounds.FourierTruncation

open HeightBounds.FourierTruncation Filter in
theorem Calibration.FrameCost.of_scalarFrameBound (h : HeightBounds.ScalarFrameBound) : Calibration.FrameCost := by
  intro _ _ p n L _ _ _ D z t tc P B d A s u l r v w hw α code e arc test hst fuel g hg
  constructor
  · refine allowed_of_offer l α g hw hst (offered h false l v w fuel) ?_
    filter_upwards [hg] with i hi
    filter_upwards [hi] with b hb
    exact ⟨congrArg (path false) hb.1, congrArg (path false) hb.2⟩
  · refine allowed_of_offer l α g⁻¹ hw hst (offered h true l v w fuel) ?_
    filter_upwards [hg] with i hi
    filter_upwards [hi] with b hb
    exact ⟨congrArg (path true) hb.1, congrArg (path true) hb.2⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel

end
end
