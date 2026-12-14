import Conjectures.Goldbach.OaiDec12B19Schanuel.Part036Transfer
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part041LatticeMaps
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part045CellGenerator
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part048SumTransfer
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part073Existence
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part087Support
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part090System
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part093ModeTail
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part100Interpolation
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part102Sample
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part109Transport

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.ModeTests.PolynomialBound
section

/-! # Bounds for a polynomial matrix (§K5)

On modes, use the nilpotent convolution (`Winding.wind`) of polynomial
coefficients. The dressed test uses the **unit radius** convolution
for arithmetic entries, with the true radius moved to input and output
weights. Column scores only; they can be read on mode index at site 0.
We finance the unimpaired unit-radius convolution via the polynomial
height, both archimedean operator and ultrametric entries, with no
degree penalty here.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Presentation Matrix Winding

section Finite

variable {X : Type}

open scoped Matrix.Norms.L2Operator in
lemma cash_wind [Fintype X] [DecidableEq X]
    {g : Matrix X X (Polynomial ℂ)} {μ : Places.Law} {d : ℕ} {b : ℝ}
    (h : MatrixHeight.MeanPolyBound μ d b g) (n : ℕ) : HeightBound μ b (wind 1 n g) := by
  apply HeightBound.iff.mpr
  apply MatrixHeight.MeanMajorant.imp h
  intro v c k
  cases v with
  | fin w =>
    intro i j
    rw [wind_apply]
    split
    · simpa only [Complex.ofReal_one, one_pow, mul_one, map_apply] using
        (k.coeff (i.1.val - j.1.val) i.2 j.2)
    · simp [Real.exp_nonneg]
  | arch σ =>
    let G := g.map (Polynomial.map σ.toAlgHom.toRingHom)
    rw [MatrixHeight.LocalBound, show (wind 1 n g).map σ = wind 1 n G from by
      ext i j
      simp [wind_apply,G,apply_ite σ]]
    apply wind_norm_le _ _ _ (Real.exp_nonneg _)
    intro z
    rw [Complex.ofReal_one,one_mul]
    convert k.arch z (Circle.norm_coe _).le using 2
    ext i j
    simp [G,MatrixHeight.run,Polynomial.eval_map]

/-- Complex diagonal weight for mark k. -/
def mark (r : ℝ) (k : ℕ) : ℂ :=
  Real.exp (-(k * Real.log r))

lemma mark_ne_zero (r : ℝ) (k : ℕ) : mark r k ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)

lemma mark_eq {r : ℝ} (hr : 0 < r) (k : ℕ) : mark r k = (r:ℂ)⁻¹ ^ k := by
  simp [mark,Real.exp_neg,Real.exp_nat_mul,Real.exp_log hr, inv_pow]

private lemma mark_cancel {r : ℝ} (hr : 0 < r) {i j : ℕ} (h : j ≤ i) :
    mark r i * (r:ℂ) ^ (i-j) = mark r j := by
  rw [mark_eq hr, mark_eq hr]
  conv_lhs =>
    lhs; rw [← Nat.add_sub_of_le h, pow_add, inv_pow (r:ℂ) (i-j)]
  rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne')), mul_one]

variable [DecidableEq X]

def unroll (r : ℝ) (n : ℕ) (X : Type) [DecidableEq X] :
    Matrix (Fin n × X) (Fin n × X) ℂ :=
  diagonal fun i => mark r i.1

lemma surj_mark [Fintype X] (r : ℝ) (k : X → ℕ) :
    Surj (diagonal fun i => mark r (k i)) := by
  intro v
  refine ⟨fun i => (mark r (k i))⁻¹ * v i, ?_⟩
  ext i
  simp [mulVec,dotProduct,diagonal_apply,mark_ne_zero]

variable [Fintype X]

lemma surj_unroll (r : ℝ) (n : ℕ) : Surj (unroll r n X) := surj_mark _ _

lemma surj_wind (r : ℝ) (n : ℕ) (g : Pairing.PolyGate X) :
    Surj (wind r n g.val) :=
  fun x => ⟨wind r n g⁻¹.val *ᵥ x, by
    rw [mulVec_mulVec, ← wind_mul, Units.mul_inv, wind_one, one_mulVec]⟩

/-- Wire all input modes in parallel by adding mode index at site zero. -/
def array (n : ℕ) (L : Layout ℝ X) : Layout ℝ (Fin n × X) :=
  (Layout.atom 0 _).prod L

variable [Nonempty X]

lemma sites_array (n : ℕ) [NeZero n] (L : Layout ℝ X) :
    (Gen.pulse (array n L)).portLayout.sites ⊆ (Gen.pulse L).portLayout.sites := by
  intro y hy
  rw [PortLayout.mem_sites] at hy ⊢
  rcases hy with h|h
  · exact Or.inl h
  rcases Layout.supp_prod (.atom 0 (Fin n)) L h with h|h
  · exact Or.inl (Layout.supp_atom _ _ h)
  · exact Or.inr h

lemma rad_array (n : ℕ) [NeZero n] (L : Layout ℝ X) :
    (Gen.pulse (array n L)).portLayout.rad ≤ (Gen.pulse L).portLayout.rad :=
  (PortLayout.rad_le_iff ..).mpr fun _ h => PortLayout.le_rad _ (sites_array _ _ h)

variable (t s r : ℝ) (n : ℕ) [NeZero n] (L : Layout ℝ X) (g : Pairing.PolyGate X)

abbrev dress : RowTest (Fin n × X) where
  g :=
    { portLayout := (Gen.pulse (array n L)).portLayout
      mat := wind 1 n g.val
      surj := surj_wind _ _ _ }
  score i := s / t + -(i.1.val * Real.log r)

lemma dress_score :
    (dress t s r n L g).g.portLayout.net.At 0 (dress t s r n L g).score := by
  intro i j h
  simp only [dress]
  rw [h.1 rfl]

lemma cash_dress {μ : Places.Law} {d : ℕ} {c : ℝ} (h : MatrixHeight.MeanPolyBound μ d c g.val) :
    HeightBound μ c (dress t s r n L g).g.mat :=
  cash_wind h n

variable (σ : Places.Arch) (G : Pairing.PolyGate X)

lemma eval_dress_mat (hr : 0 < r)
    (hg : ∀ i j k, (G.val i j).coeff k = σ ((g.val i j).coeff k)) :
    ((dress t s r n L g).eval σ).mat =
      unroll r n X * (dilation t s _ * wind r n G.val) := by
  ext i j
  rw [RowTest.eval_mat]
  simp only [dress, Real.exp_add, Complex.ofReal_mul, unroll, diagonal_mul, dilation,
    Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul,
    wind_apply, hg, Complex.ofReal_one, one_pow, mul_one]
  split
  · rw [← mark, ← mark_cancel hr (by assumption)]
    ring
  · simp

lemma eval_dress (hr : 0 < r)
    (hg : ∀ i j k, (G.val i j).coeff k = σ ((g.val i j).coeff k)) :
    (Trace.leaf (dress t s r n L g)).eval σ =
      (Gen.pulse (array n L)).pp.push _ ((surj_unroll r n).mul
        ((Surj.dilation t s _).mul (surj_wind r n G))) := by
  rw [Trace.eval_leaf]
  simp only [Gen.pp, PP.push, Gen.push, Gen.rows, Gen.pulse]

  congr 2
  ext (_|i) j
  · contradiction
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  change Fin n × X at j
  erw [← eval_dress_mat t s r n L g σ G hr hg]
  simp [Matrix.one_apply]
  erw [Fintype.sum_eq_single j]
  · simp
  · intro a ha; simp [ha]




end Finite

section Families

open Calibration

abbrev rackArray (X : Reg ℕ) (n : ℕ → ℕ) [∀ b, NeZero (n b)] : Reg ℕ :=
  .mkOf fun b => Fin (n b) × X b

lemma Decode.dress [Sound] {W : Env ℕ} {d : Bulk ℕ} (X : Reg ℕ)
    (n : ℕ → ℕ) [∀ b, NeZero (n b)]
    (L : ∀ b, Layout ℝ (X b)) (g G : ∀ b, Pairing.PolyGate (X b)) (σ : ℕ → Places.Arch)
    (s r : ℝ) (hr : 0 < r)
    (hg : ∀ b i j k, ((G b).val i j).coeff k = σ b (((g b).val i j).coeff k))
    (p : Rep W d (rackArray X n))
    (hp : ∀ b, p.pp b = (Gen.pulse (array (n b) (L b))).pp) :
    Decode σ (fun b => .leaf (dress (W.t b) s r (n b) (L b) (g b)))
      ((ShiftedLattice.shift (p.lat.push (rackArray X n) _ (fun b => surj_wind r (n b) (G b))) s).push
        (rackArray X n) _ (fun b => surj_unroll r (n b))) := by
  simp only [Lat.shift_eq, Lat.push_push]
  rw [←Rep.push_lat]
  refine ⟨_,rfl, fun b => ?_⟩
  rw [Rep.push_pp, hp]
  exact (eval_dress (W.t b) s r (n b) (L b) (g b) (σ b) (G b) hr (hg b)).symm

abbrev modeRack (X : Rack) (width : ℕ → ℕ → ℕ) [∀ n b, NeZero (width n b)] :
    Rack := fun n => rackArray (X n) (width n)

open Filter

lemma Funded.dress (p : Plan) (X : Rack)
    (width : ℕ → ℕ → ℕ) [∀ n b, NeZero (width n b)] (s : ℝ) (r : ℕ → ℝ)
    (L : ∀ n b, Layout ℝ (X n b)) (g : ∀ n b, Pairing.PolyGate (X n b))
    (hr : p.Budget (fun n b => (Gen.pulse (L n b)).portLayout.rad))
    (hn : p.Bounded (fun n b => (Gen.pulse (L n b)).portLayout.sites.card))
    {c : Dim} (hc : p.Cheap c)
    (h : ∀ᶠ n in p.U, ∀ᶠ b in cloud, ∃ d, MatrixHeight.MeanPolyBound (p.μ n) d (c n b) (g n b).val) :
    Funded p (modeRack X width).dim (X := fun n => modeRack X width n)
      (fun n b => .leaf (dress (p.t n b) s (r n) (width n b) (L n b) (g n b))) := by
  refine Funded.leaf _ _ (hr.mono ?_) (hn.mono ?_) hc
    (fun n b => dress_score _ _ _ _ _ _) ?_ (fun _ _ => le_rfl)
  · exact .of_forall fun n => .of_forall fun b => rad_array ..
  · exact .of_forall fun n => .of_forall fun b =>
      Nat.cast_le.mpr (Finset.card_le_card (sites_array _ _))
  · exact h.mono fun _ hh => hh.mono fun _ ⟨_,he⟩ => cash_dress _ _ _ _ _ _ he

end Families

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Winding.Radii
section

/-!
# Two radii

Metric part of the center recovery estimate (Schanuel §K.4).
Assume two sets of window innovations (flag allocated to two inputs),
with small mean volume excess and (after an adjustment) small deficit
in volume of meet across the two sets. The second input is near a
reference. Show that the first innovations are close on average to
the same reference among windows, and even read off the middle window
of *any* close input having monotone innovations.

Also record error propagation for candidate terms.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Winding

open ShiftedLattice Window

section

variable {X Y : Type*} [Lattice X] [Book X] [Lattice Y] [Book Y]
variable [MetricSpace Y]
variable {P : ℕ}

/-- Estimates at one radius.

`I`: window innovations flag.
`s`: reference at window level.
`x`: Fourier batch.
`z`: adjusted innovations.
-/
structure Spoke (I : Fin P → X → Y) (L ε : ℝ) (s : Y) (x : X) (z : Fin P → Y) :
    Prop where
  budget : vol x ≤ vol s + ε^2/L
  strip : ∀ p, Strip (z p) s (5*L)
  tax : ∀ p, vol (z p) ≤ vol (I p x) + ε^2/L
  change : ∀ p, |dist (z p) s - dist (I p x) s| ≤ ε

namespace Spoke

variable {I : Fin P → X → Y} {L ε : ℝ} {s : Y} {x x' : X} {z z' : Fin P → Y}

lemma excess (h : Spoke I L ε s x z) (hi : Flag I) :
    ∑ p, (vol (z p) - vol s) ≤ P * (2*(ε^2/L)) := by
  have t := Finset.sum_le_sum (s := Finset.univ) (fun p _ => h.tax p)
  rw [Finset.sum_add_distrib, hi.vol_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at t
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have b := mul_le_mul_of_nonneg_left h.budget (Nat.cast_nonneg (α := ℝ) P)
  linear_combination t + b

lemma loss (h : Spoke I L ε s x z) (k : Spoke I L ε s x' z') (p : Fin P) :
    vol s - vol (z p ⊓ z' p) ≤ 5*L := by
  have d := vol_mono (le_inf (h.strip p).lower (k.strip p).lower)
  rw [vol_shift] at d
  linear_combination d

variable [Priced Y]
variable {ι : Type} {w : Presentation.ThermalScale ι} {m : ι → ℕ} {u v : ℝ}

lemma apart (h : Spoke I L ε s x z) (k : Spoke I L ε s x' z')
    (hi : Flag I) (wok : WidthOK w P m u v L ε)
    (pair : ∀ p, Good L ε p → vol s ≤ vol (z p ⊓ z' p)) :
    ∑ p, dist (z p) (z' p)^2 ≤ P * (60*ε^2) := by
  have e := wok.L_pos
  have loss := wok.deficit_sum _ (fun p => (h.loss k p).trans (by gcongr; norm_num))
    (fun p gp => sub_nonpos.mpr (pair p gp))
  have per p :
      dist (z p) (z' p)^2 ≤
        (10*L) * ((vol (z p) - vol s) + (vol (z' p) - vol s) +
          2*(vol s - vol (z p ⊓ z' p))) := by
    have t := ((h.strip p).trans (k.strip p).symm).dist_sq_le
    rw [gap_eq_inf, gap_eq_inf, inf_comm (z' p)] at t
    linear_combination t
  apply (Finset.sum_le_sum (fun p _ => per p)).trans
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (h.excess hi) (k.excess hi))
      (mul_le_mul_of_nonneg_left loss (by norm_num))) (by positivity)).trans
  exact le_of_eq (by field_simp; ring)

/-- Use an adjustment that preserves calls and moves the window
reference by only ε²/L in Strip. -/
lemma of_calls (hi : Flag I) (wok : WidthOK w P m u v L ε)
    (budget : vol x ≤ vol s + ε^2/L)
    {a : X} (ha : ∀ p, I p a = s)
    (near : Strip x a (4*L))
    {t : Y} (moved : Strip t s (ε^2/L))
    (calls : ∀ p, call (z p) t = call (I p x) s ∧ call t (z p) = call s (I p x)) :
    Spoke I L ε s x z where
  budget := budget
  strip p := by
    have j : Strip (z p) t (4*L) := by
      rw [strip_iff, (calls p).1, (calls p).2, ← strip_iff, ← ha p]
      exact hi.strip near p
    exact (j.trans (moved.mono (wok.fee_le.trans (wok.small.trans wok.one_L)))).mono
      (by linarith)
  tax p := by
    have ht := vol_mono moved.1
    rw [vol_shift] at ht
    have g := congrFun (calls p).1 0
    have d := congrFun (calls p).2 0
    simp only [call, shift_zero, gap] at g d
    rw [sup_comm t, sup_comm s] at g
    linear_combination ht + d - g
  change p := by
    have e : dist (z p) t = dist (I p x) s := by
      rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, Priced.dist_sq, Priced.dist_sq,
        (calls p).1, (calls p).2]
    rw [← e, dist_comm (z p), dist_comm (z p)]
    exact (abs_dist_sub_le _ _ _).trans (moved.symm.dist_le.trans wok.fee_le)

private lemma sq_four {a b c d t : ℝ} (ht : 0 ≤ t) (g : t ≤ a + b + c + d) :
    t^2 ≤ 4 * (a^2 + b^2 + c^2 + d^2) := by
  apply (pow_le_pow_left₀ ht g 2).trans
  linear_combination sq_nonneg (a+b-c-d) + 2*sq_nonneg (a-b) + 2*sq_nonneg (c-d)

variable [MetricSpace X] [Priced X]

/-- Read the middle innovation of an input `b` close to the first batch. -/
lemma recover (h : Spoke I L ε s x z) (k : Spoke I L ε s x' z')
    (hi : Flag I) (wok : WidthOK w P m u v L ε)
    (pair : ∀ p, Good L ε p → vol s ≤ vol (z p ⊓ z' p))
    {a b : X} (ha : ∀ p, I p a = s) (ea : dist x' a ≤ 4*ε)
    (hb : Monotone (fun p => I p b)) (eb : dist x b ≤ 20*ε)
    {p : Fin P} (hp : p.val = P/2) :
    dist (I p b) s ≤ 64*ε := by
  have pp : 0 < (P:ℝ) := by exact_mod_cast p.pos
  have bound q :
      dist (I q b) s ≤ dist (I q x) (I q b) + dist (z q) (z' q)
        + dist (I q x') (I q a) + 2*ε := by
    rw [ha, dist_comm (I q x)]
    linear_combination
      dist_triangle (I q b) (I q x) s + (abs_le.mp (h.change q)).1 +
      dist_triangle (z q) (z' q) s + (abs_le.mp (k.change q)).2
  have total : ∑ q, dist (I q b) s ^ 2 ≤ P * (1920 * ε^2) := by
    have A := (hi.dist_sum_le x' a).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg ea 2) pp.le)
    have B := (hi.dist_sum_le x b).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg eb 2) pp.le)
    apply (Finset.sum_le_sum (fun q _ => sq_four dist_nonneg (bound q))).trans
    rw [← Finset.mul_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    linear_combination 4*A + 4*B + 4*h.apart k hi wok pair
  have := wok.pos
  refine (sq_le_sq₀ dist_nonneg (by positivity : 0 ≤ 64*ε)).mp
    ((half_le_twice_avg (.inl hb) s p hp).trans ?_)
  have Q := (div_le_iff₀' pp).mpr total
  linear_combination 2*Q + 256*sq_nonneg ε

end Spoke
end

open Pairing

/-- Propagate small squared errors through candidate terms. -/
lemma reading_error {X : Type*} [Lattice X] [Book X] [MetricSpace X] [Priced X]
    {α : Type*} (T : Term α) {x y : α → X} {e : ℝ}
    (h : ∀ a ∈ T.support, dist (x a) (y a)^2 ≤ e) :
    dist (T.read x) (T.read y)^2 ≤ T.size * e := by
  induction T with
  | leaf a t => simpa [Term.read] using h a (by simp)
  | sup _ _ l r =>
    rw [Term.size, Nat.cast_add, add_mul]
    refine le_trans ?_ (add_le_add (l fun _ i => h _ (by simp [i]))
      (r fun _ i => h _ (by simp [i])))
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (dist_sup_inf_le ..)
  | inf _ _ l r =>
    rw [Term.size, Nat.cast_add, add_mul]
    refine le_trans ?_ (add_le_add (l fun _ i => h _ (by simp [i]))
      (r fun _ i => h _ (by simp [i])))
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (dist_sup_inf_le ..)

end OAI.NumberTheory.Transcendence.Schanuel.Winding

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Winding.Basis
section

/-!
# Fourier batches

`Grid n x y` says that after inverse Fourier transform, `y` agrees
with batch samples `x` on the ultrafamily of grids. This module records
rules for building grids and for transferring volume and distance
estimates to a grid.
-/

noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel

open OAI.Analysis.MatrixNorm

open Presentation Batch Window Circuit Matrix Filter ShiftedLattice Pairing
open scoped Kronecker

variable {ι : Type} {W : Env ι} {X Y : ThermalReg W.thermalScale}
variable [Sound]

namespace Presentation.Batch.Tabulates

lemma constant [HasCellAction] (J : Reg ι) (x : Presentation.Cell W X) :
    Tabulates J (fun _ => x) ((Wiring.pack (cellO W (J.post W)) x)) := by
  obtain ⟨p, hp, ep⟩ := x.small
  rw [Tabulates, Cell.pack_val _ _ (Rep.small_origin ..) hp rfl ep.symm, ← Rep.rescale_lat]
  exact ⟨_, _, laced_repeat J X p _ (fun _ => rfl), fun _ => ep, rfl⟩

lemma pushes {J : Reg ι} {x : Index J → Presentation.Cell W X} {z : Index J → Presentation.Cell W Y}
    {y : Presentation.Cell W ((J.post W).prod X)} {b : Presentation.Cell W ((J.post W).prod Y)}
    (h : Tabulates J x y)
    (M : ∀ i, J i → Matrix (Y i) (X i) ℂ)
    (k : ∀ j, Pushes (x j) (z j) (fun i => M i (j i)))
    (f : Pushes y b (fun i => rowBlockDiagonal (M i))) :
    Tabulates J z b := by
  classical
  let u : Index J := fun _ => Classical.ofNonempty
  have hs (i) (t) : Surj (M i t) := by
    simpa using (k (Function.update u i t)).surj i
  exact h.push (k u).peer.fits M hs f.surj (fun j => (k j).push) f.push

end Presentation.Batch.Tabulates

namespace Winding

variable [HasCellAction]
variable (n : ι → ℕ) [∀ i, NeZero (n i)]

/-- Inverse Fourier gate. -/
abbrev idftG (X : ThermalReg W.thermalScale) : (GateSystem.Gate (GateSystem.pair (modes W n) X) (GateSystem.pair (modes W n) X)) :=
  (GateSystem.par (MatrixIso.unitary _ (fun i => (dft (n i))ᴴ)
    (fun i => by rw [conjTranspose_conjTranspose, dft_conjTranspose_mul])) idG)

lemma idft_motif (x : Presentation.Cell W X) :
    run (idftG n X) (motif n x) = motif n x := by
  rw [motif, idftG, run_par, run_id, ← Cell.base_eq, MatrixIso.run_unitary_base]

abbrev Coord := Index (rack n)

abbrev phases (j : Coord n) : ι → Circle := fun i => sample (j i)

/-- `y` tabulates `x` in Fourier basis. -/
def Grid (x : Coord n → Presentation.Cell W X) (y : Presentation.Cell W ((GateSystem.pair (modes W n) X))) : Prop :=
  Tabulates (rack n) x (run (idftG n X) y)

namespace Grid

lemma constant (x : Presentation.Cell W X) : Grid n (fun _ => x) (motif n x) := by
  rw [Grid, idft_motif]
  exact .constant _ _

variable {n} {x x' : Coord n → Presentation.Cell W X} {y y' : Presentation.Cell W ((GateSystem.pair (modes W n) X))}

lemma pushes {z : Coord n → Presentation.Cell W Y} {b : Presentation.Cell W ((GateSystem.pair (modes W n) Y))}
    (h : Grid n x y)
    (M : ∀ i, Fin (n i) → Matrix (Y i) (X i) ℂ)
    (k : ∀ j, Pushes (x j) (z j) (fun i => M i (j i)))
    (f : Pushes y b (fun i => spin (n i) (M i))) :
    Grid n z b := by
  refine Tabulates.pushes h M k ?_
  have g := (Cell.pushes_run (idftG n X) y).inverse (U := fun i => dft (n i) ⊗ₖ 1)
    (fun i => by rw [MatrixIso.mat_par, MatrixIso.mat_idG, MatrixIso.mat_unitary,
      ← mul_kronecker_mul, dft_mul_conjTranspose, Matrix.mul_one, one_kronecker_one])
  apply ((g.trans f).trans (Cell.pushes_run (idftG n Y) b)).congr
  intro i
  rw [MatrixIso.mat_par, MatrixIso.mat_idG, MatrixIso.mat_unitary, spin]
  rw [Matrix.mul_assoc, ← mul_kronecker_mul, dft_conjTranspose_mul, Matrix.mul_one,
    one_kronecker_one, Matrix.mul_one, ← Matrix.mul_assoc, ← mul_kronecker_mul,
    dft_conjTranspose_mul, Matrix.mul_one, one_kronecker_one, Matrix.one_mul]

lemma sup (h : Grid n x y) (k : Grid n x' y') :
    Grid n (fun j => x j ⊔ x' j) (y ⊔ y') := by
  rw [Grid, LatticeAction.run_sup]
  exact Tabulates.sup h k

lemma inf (h : Grid n x y) (k : Grid n x' y') :
    Grid n (fun j => x j ⊓ x' j) (y ⊓ y') := by
  rw [Grid, LatticeAction.run_inf]
  exact Tabulates.inf h k

lemma shift (h : Grid n x y) (s : ℝ) :
    Grid n (fun j => ShiftedLattice.shift (x j) s) (ShiftedLattice.shift y s) := by
  rw [Grid, LatticeAction.run_shift]
  exact Tabulates.shift h s

lemma read {α : Type*} (T : Term α) {x : Coord n → α → Presentation.Cell W X}
    {y : α → Presentation.Cell W ((GateSystem.pair (modes W n) X))}
    (h : ∀ a ∈ T.support, Grid n (fun j => x j a) (y a)) :
    Grid n (fun j => T.read (x j)) (T.read y) := by
  induction T with
  | leaf a t => exact (h a (by simp)).shift t
  | sup _ _ l r =>
    exact (l fun _ i => h _ (by simp [i])).sup (r fun _ i => h _ (by simp [i]))
  | inf _ _ l r =>
    exact (l fun _ i => h _ (by simp [i])).inf (r fun _ i => h _ (by simp [i]))

lemma strip (h : Grid n x y) (k : Grid n x' y') (hc : Cheap W.toPace (rack n))
    {r : ℝ} (g : ∀ j, Strip (x j) (x' j) r) : Strip y y' r := by
  rw [← LatticeAction.strip_run (idftG n X)]
  exact Tabulates.strip h k hc g

lemma volume (h : Grid n x y) (hc : Cheap W.toPace (rack n)) :
    Mean W.U (rack n) (fun j => vol (x j)) (vol y) := by
  rw [← LatticeAction.vol_run (idftG n X)]
  exact Tabulates.volume h hc

lemma dist_sq_le (h : Grid n x y) (k : Grid n x' y') (hc : Cheap W.toPace (rack n))
    {a : Coord n → ℝ} {b : ℝ} (hm : Mean W.U (rack n) a b)
    (g : ∀ j, dist (x j) (x' j) ^ 2 ≤ a j) : dist y y' ^ 2 ≤ b := by
  rw [← dist_run (idftG n X)]
  exact Tabulates.dist_sq_le h k hc hm g

end Grid

variable {n}

section
omit [Sound] [HasCellAction]

open MeasureTheory Topology

lemma phase_tendsto (U : Ultrafilter ι) (j : Coord n) :
    Tendsto (phases n j) U (𝓝 (limUnder U (phases n j))) :=
  (U.map _).le_nhds_lim

lemma phase_mean {U : Ultrafilter ι} {f : Circle → ℝ} (hf : Continuous f)
    (hn : Tendsto n U atTop) :
    Mean U (rack n) (fun j => f (limUnder U (phases n j)))
      (∫ z, f z ∂circleMeasure) := by
  refine ⟨(fun i t => f (sample t)), fun j => hf.tendsto _ |>.comp (phase_tendsto U j), ?_⟩
  refine ((sample_mean hf).comp hn).congr fun i => ?_
  rw [rack_dim n]
  rfl

/-- Recenter a circle family by multiplying by a grid point at each index. -/
lemma recenter {U : Filter ι} (hn : Tendsto n U atTop)
    (z : ι → ℂ) {r : ℝ} (hr : 0 < r) (hz : ∀ i, ‖z i‖ = r) :
    ∃ j : Coord n, Tendsto (fun i => z i * (phases n j i : ℂ)) U (𝓝 (r : ℂ)) := by
  have ne i : z i ≠ 0 := norm_ne_zero_iff.mp ((hz i).trans_ne hr.ne')
  let f : ι → Circle := fun i => ⟨(r : ℂ) / z i, by
    change (r : ℂ) / z i ∈ Metric.sphere 0 1
    simp [hz, abs_of_pos hr, hr.ne']⟩
  choose j hj using fun i => sample_net (NeZero.pos (n i)) (f i)
  refine ⟨j, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have h : Tendsto (fun i => r * (8 / (n i:ℝ))) U (𝓝 0) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat (8:ℝ)).comp hn).const_mul r
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) h
  have e : z i * (f i : ℂ) = r := mul_div_cancel₀ _ (ne i)
  rw [← e, dist_eq_norm, ← mul_sub, norm_mul, hz, ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (hj i) hr.le

def fieldSample (z : ι → ℂ) (j : Coord n) : ι → ℂ :=
  fun i => z i * (phases n j i : ℂ)

lemma norm_fieldSample (z : ι → ℂ) (j : Coord n) (i : ι) :
    ‖fieldSample z j i‖ = ‖z i‖ := by
  rw [fieldSample, norm_mul, Circle.norm_coe, mul_one]

lemma tendsto_fieldSample {U : Ultrafilter ι} {z : ι → ℂ} {r : ℂ}
    (hz : Tendsto z U (𝓝 r)) (j : Coord n) :
    Tendsto (fieldSample z j) U (𝓝 (r * (limUnder U (phases n j) : Circle))) :=
  hz.mul ((continuous_subtype_val.tendsto _).comp (phase_tendsto U j))

lemma rotate_mean {U : Filter ι} {z : ι → ℂ} {f : (ι → ℂ) → ℝ} {a : ℝ}
    (h : Mean U (rack n) (fun j => f (fieldSample z j)) a) (k : Coord n) :
    Mean U (rack n) (fun j => f (fieldSample (fieldSample z k) j)) a := by
  obtain ⟨g,hg,h⟩ := h
  let e (i) : Fin (n i) ≃ Fin (n i) := Equiv.addLeft (k i)
  refine ⟨(fun i j => g i (e i j)), fun j => ?_, h.congr fun i => ?_⟩
  · have : fieldSample (fieldSample z k) j = fieldSample z (n := n) (fun i => e i (j i)) := by
      funext i
      simp [fieldSample, phases, e, mul_assoc, sample_add]
    beta_reduce
    rw [this]
    exact hg (fun i => e i (j i))
  · exact congrArg (· / _) ((e i).sum_comp (g i)).symm

/-! ### Spectators -/

omit [Sound] [HasCellAction] in
lemma spin_frame {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (q : ℕ) (M : Fin q → Matrix X Y ℂ) :
    spin q (fun j => M j ⊗ₖ (1 : Matrix Z Z ℂ)) =
      (Equiv.prodAssoc _ _ _).pmat ℂ * ((spin q M ⊗ₖ (1 : Matrix Z Z ℂ)) *
        (Equiv.prodAssoc _ _ _).symm.pmat ℂ) := by
  rw [Equiv.mul_pmat, Equiv.pmat_mul]
  ext ⟨i,x,a⟩ ⟨j,y,b⟩
  rw [spin_apply, submatrix_apply, submatrix_apply, kroneckerMap_apply, spin_apply]
  change (dft q * diagonal (fun k => M k x y * (1 : Matrix Z Z ℂ) a b) * (dft q)ᴴ) i j =
    (dft q * diagonal (fun k => M k x y) * (dft q)ᴴ) i j * (1 : Matrix Z Z ℂ) a b
  by_cases h : a = b <;> simp [Matrix.one_apply, h]

end

lemma adjoin_spin {B : ThermalReg W.thermalScale} {z : Presentation.Cell W ((GateSystem.pair (modes W n) X))}
    {y : Presentation.Cell W ((GateSystem.pair (modes W n) Y))}
    (M : ∀ i, Fin (n i) → Matrix (Y i) (X i) ℂ) {b : Presentation.Cell W B}
    (h : Pushes ((Wiring.pack z b)) ((Wiring.pack y b)) (fun i => spin (n i) (M i) ⊗ₖ 1)) :
    Pushes (adjoin z b) (adjoin y b)
      (fun i => spin (n i) (fun j => M i j ⊗ₖ 1)) := by
  have a := (Cell.pushes_run assocG ((Wiring.pack z b))).inverse
    (U := fun i => (Equiv.prodAssoc _ _ _).symm.pmat ℂ)
    (fun i => Equiv.pmat_symm_mul (Equiv.prodAssoc (Fin (n i)) (X i) (B i)))
  apply ((a.trans h).trans (Cell.pushes_run assocG _)).congr
  exact fun i => (spin_frame _ _).symm

lemma spectator_pack {α : Type*} (T : Term α) (x : α → Presentation.Cell W X) (b : Presentation.Cell W Y) :
    (Wiring.pack (T.read x) b) = T.read (fun i => (Wiring.pack (x i) b)) :=
  Term.map_interp (fun z => (Wiring.pack z b)) (fun _ _ => LatticeAction.inf_pack ..)
    (fun _ _ => LatticeAction.sup_pack ..) (fun _ _ => LatticeAction.shift_pack ..) T
    (fun _ _ => rfl)

lemma spectator_adjoin {α : Type*} (T : Term α) {A : ThermalReg W.thermalScale}
    (y : α → Presentation.Cell W ((GateSystem.pair A X))) (b : Presentation.Cell W Y) :
    adjoin (T.read y) b = T.read (fun i => adjoin (y i) b) := by
  rw [adjoin, spectator_pack]
  exact Term.map_interp (run assocG) (LatticeAction.run_inf _) (LatticeAction.run_sup _)
    (fun _ _ => LatticeAction.run_shift ..) T (fun _ _ => rfl)

/-- Term rule for Fourier grids with a spectator. -/
lemma Grid.spectator {α : Type*} (T : Term α) (b : Presentation.Cell W Y)
    {x : Coord n → α → Presentation.Cell W X} {y : α → Presentation.Cell W ((GateSystem.pair (modes W n) X))}
    (h : ∀ a ∈ T.support, Grid n (fun j => (Wiring.pack (x j a) b)) (adjoin (y a) b)) :
    Grid n (fun j => (Wiring.pack (T.read (x j)) b)) (adjoin (T.read y) b) := by
  simp_rw [spectator_pack, spectator_adjoin]
  exact Grid.read T h

/-! ### Rotating to face a maximum -/

/-- Suppose batches on a radius are obtained in the form
`Y(z)` tabulating the samples `S(z ω^j)`. Then any volume attained
by a batch is attained with the phases recentered to have limit one.
-/
lemma face_volume {S : (ι → ℂ) → Presentation.Cell W X}
    {Y : (ι → ℂ) → Presentation.Cell W ((GateSystem.pair (modes W n) X))} {r : ℝ} (hr : 0 < r)
    (g : ∀ z, (∀ i, ‖z i‖ = r) → Grid n (fun j => S (fieldSample z j)) (Y z))
    (hc : Cheap W.toPace (rack n))
    (hn : Tendsto n W.U atTop)
    (z₀ : ι → ℂ) (hz₀ : ∀ i, ‖z₀ i‖ = r) :
    ∃ z, (∀ i, ‖z i‖ = r) ∧ Tendsto z W.U (nhds (r : ℂ)) ∧ vol (Y z₀) = vol (Y z) := by
  obtain ⟨k,hk⟩ := recenter hn z₀ hr hz₀
  have e i : ‖fieldSample z₀ k i‖ = r := (norm_fieldSample _ _ i).trans (hz₀ i)
  refine ⟨fieldSample z₀ k, e, hk, ?_⟩
  exact (rotate_mean (f := fun p => vol (S p)) ((g z₀ hz₀).volume hc) k).unique
    ((g _ e).volume hc)

/-- Deficit-with-distance estimate survives batching on a grid.

Here `f` records reference volumes on the circle; `c` their mean.
`b` is a reference level. Use at a favorable phase (volume at least
`b`), while `c` has small excess above `b`. -/
lemma Grid.estimate {x x' : Coord n → Presentation.Cell W X} {y y' : Presentation.Cell W ((GateSystem.pair (modes W n) X))}
    (h : Grid n x y) (k : Grid n x' y')
    (hc : Cheap W.toPace (rack n)) (hn : Tendsto n W.U atTop)
    {L ε b : ℝ} (hL : 0 < L) (hε : 0 ≤ ε)
    {f : Circle → ℝ} (hf : Continuous f)
    (fc : (∫ z, f z ∂circleMeasure) ≤ b + ε^2/(16*L))
    (high : b ≤ vol y)
    (bound : ∀ j, dist (x j) (x' j)^2 ≤
      16*L * (f (limUnder W.U (phases n j)) - vol (x j)) + 9*ε^2) :
    dist y y' ≤ 4*ε ∧ vol y ≤ b + ε^2/L := by
  have initial := h.dist_sq_le k hc
    ((((phase_mean hf hn).sub (h.volume hc)).mul (16*L)).add (.const (9*ε^2)))
    bound
  have low := (le_div_iff₀' (show 0 < 16*L by positivity)).mp (sub_le_iff_le_add'.mpr fc)
  constructor
  · refine (sq_le_sq₀ dist_nonneg (by positivity : 0 ≤ 4*ε)).mp ?_
    have d := mul_le_mul_of_nonneg_left high hL.le
    linear_combination initial + low + 16*d + 6*sq_nonneg ε
  · refine sub_le_iff_le_add'.mp ((le_div_iff₀' hL).mpr ?_)
    linear_combination (initial + low + sq_nonneg (dist y y') + 6*sq_nonneg ε)/16

end Winding
end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ModeTests.Pullback
section

/-! # Conditioning readable waves by arithmetic pullbacks (§K5)

A pull can be financed if we have a constant-cost split: one paid push
and fiber suffice; the inverse is only used semantically.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Calibration Presentation Matrix Filter ShiftedLattice

variable [Sound]

lemma Decode.fiber {W : Env ℕ} {d : Bulk ℕ} {X Y : Frame ℕ}
    {σ : ℕ → Places.Arch} {r : ∀ b, Trace ((X.sum Y) b)} {x : Lat W d (X.sum Y)}
    (h : Decode σ r x) :
    Decode σ (fun b => (r b).fiber) (x.pull Y _ (fun _ => Inj.inr ..)) := by
  obtain ⟨p,rfl,hp⟩ := h
  refine ⟨p.fiber,p.fiber_lat,fun b => ?_⟩
  rw [Rep.fiber_pp,hp,Trace.eval_fiber]

private lemma pull_after_split {W : Env ℕ} {d : Bulk ℕ} {X Y Z : Frame ℕ}
    (y : Lat W d Y) (M : Mats Y X) (A : Mats (Z.sum X) Y)
    (hm : ∀ b, Inj (M b)) (ha : ∀ b, Surj (A b)) (hi : ∀ b, Inj (A b))
    (hp : ∀ b v, A b *ᵥ M b *ᵥ v = PP.pad _ v) :
    (y.push (Z.sum X) A ha).pull X _ (fun _ => Inj.inr ..) = y.pull X M hm := by
  choose N h using fun b => (ha b).right
  have k b : N b * A b = 1 := by
    refine ext_iff_mulVec.mpr fun v => hi b ?_
    rw [← mulVec_mulVec,mulVec_mulVec _ _ (N b),h,one_mulVec,one_mulVec]
  rw [Lat.push_eq_pull _ _ _ N ha (fun b => Inj.of_left (h b)) h k, Lat.pull_pull]
  apply Lat.pull_congr
  refine .of_forall fun b => ext_iff_mulVec.mpr fun v => hi b ?_
  rw [mulVec_mulVec,← Matrix.mul_assoc,h,Matrix.one_mul,
    fromRows_mulVec,one_mulVec,zero_mulVec,hp]
  rfl

namespace Reads

variable {p : Plan} {f : SelectedScales p} {D : Dim} {d : ℕ → Bulk ℕ} {X Y : ℕ → Frame ℕ}

lemma fiber {x : Wave f d (fun n => (X n).sum (Y n))}
    (hx : Reads f D d _ x) :
    Reads f D d Y (fun i s => (x i s).pull _ _ (fun _ => Inj.inr ..)) :=
  let ⟨_,hr,h⟩ := hx
  ⟨_, hr.fiber,h.mono fun _ k s => (k s).fiber⟩

lemma pull {y : Wave f d Y} (hy : Reads f D d Y y)
    (X : ℕ → Frame ℕ) (M : ∀ n, Mats (Y n) (X n))
    (hm : ∀ n b, Inj (M n b)) (hf : ∀ n b, CanPull (M n b)) :
    Reads f D d X (fun i s => (y i s).pull _ (M _) (hm _)) := by
  classical
  choose A hA using hf
  let Z n : Frame ℕ := { idx := fun b => (A n b).J }
  refine (hy.push (fun n => (Z n).sum (X n)) _ (fun n b => (A n b).surj) hA).fiber.congr ?_
  exact .of_forall fun i s => pull_after_split _ _ _ _ _
    (fun b => (A (f.n i) b).inj) (fun b => (A (f.n i) b).pad)

lemma inf {x y : Wave f d X} (hx : Reads f D d X x) (hy : Reads f D d X y) :
    Reads f D d X (fun i s => x i s ⊓ y i s) :=
  (hx.sum hy).pull X _ (fun _ _ => Inj.graph 1) (fun _ _ => CanPull.diag _)

end Reads

private lemma push_inf {W : Env ℕ} {d : Bulk ℕ} {X : Frame ℕ}
    (x y : Lat W d X) (M : Mats X X) (hm : ∀ b, Surj (M b)) :
    (x ⊓ y).push X M hm = x.push X M hm ⊓ y.push X M hm := by
  choose N h using fun b => (hm b).right
  have k b : N b * M b = 1 := mul_eq_one_comm.mp (h b)
  simp only [Lat.push_eq_pull _ _ _ N hm (fun b => Inj.of_left (h b)) h k, Lat.pull_inf]

lemma Tuned.inf {p : Plan} {f : SelectedScales p} {D : Dim} {X : Rack} {m : DistanceTest X} {x y : On f X}
    (hx : Tuned f D X m x) (hy : Tuned f D X m y) :
    Tuned f D X m (fun i s => x i s ⊓ y i s) := by
  intro t
  refine ((hx t).inf (hy t)).congr (.of_forall fun i s => ?_)
  rw [← push_inf, ← shift_inf]
  rfl

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Winding.Image
section

/-!
# Using valid readings

The intended interpretation by pushes.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Winding

open Presentation Circuit Pairing Filter Matrix

variable {ι : Type} {W : Env ι} [Sound] {X Y : ThermalReg W.thermalScale} {r B : ℝ}

lemma pushes_takeImage {M : Mats Y.toFrame X}
    (h : BoundedSurj W.thermalScale X Y M B) (x : Presentation.Cell W X) :
    Pushes x (takeImage Y x M) M :=
  Classical.epsilon_spec (h.exists_push x)

variable {g : ∀ i, PolyGate (X i)}

lemma Valid.pushes_turn (h : Valid W.thermalScale X r g B)
    (θ : ι → Circle) (x : Presentation.Cell W X) :
    Pushes x (Winding.turn r θ g x) (fun i => (Pairing.eval (r * (θ i : ℂ)) (g i)).val) :=
  pushes_takeImage (h.turn θ) x

variable [HasCellAction]

lemma Valid.turn_eq_run (h : Valid W.thermalScale X r g B)
    (θ : ι → Circle) (x : Presentation.Cell W X) (d : (GateSystem.Gate X X))
    (e : ∀ᶠ i in W.U, d.mat i = (Pairing.eval (r * (θ i : ℂ)) (g i)).val) :
    Winding.turn r θ g x = run d x :=
  (h.pushes_turn θ x).unique ((Cell.pushes_run d x).congr' (h.pushes_turn θ x).surj e)

lemma Valid.pushes_wound (h : Valid W.thermalScale X r g B)
    (n : ι → ℕ) [∀ i, NeZero (n i)] (x : Presentation.Cell W X) :
    Pushes (motif n x) (wound r n g x) (fun i => wind r (n i) (g i).val) :=
  pushes_takeImage (h.boundedSurj_wind n) _

lemma Valid.pushes_orbit (h : Valid W.thermalScale X r g B)
    (n : ι → ℕ) [∀ i, NeZero (n i)] (x : Presentation.Cell W X) :
    Pushes (motif n x) (orbit r n g x) (fun i => loop r (n i) (g i).val) :=
  pushes_takeImage (h.boundedSurj_loop n) _

variable (n : ι → ℕ) [∀ i, NeZero (n i)]

omit [Sound] [HasCellAction] in
lemma valid_one (w : ThermalScale ι) (X : Reg ι) (r : ℝ) :
    Valid w X r (fun _ => 1) 0 := by
  intro θ
  simp only [map_one, Units.val_one]
  exact BoundedSurj.one

lemma wound_one (x : Presentation.Cell W X) :
    wound r n (fun _ => 1) x = motif n x := by
  apply ((valid_one W.thermalScale X r).pushes_wound n x).unique
  simp only [Units.val_one, wind_one]
  exact Pushes.refl _

lemma Valid.wound_of_one (h : Valid W.thermalScale X r g B)
    (e : ∀ᶠ i in W.U, g i = 1) (x : Presentation.Cell W X) :
    wound r n g x = motif n x :=
  (h.pushes_wound n x).unique ((Pushes.refl _).congr' (h.pushes_wound n x).surj
    (e.mono fun i hi => by simp [hi, wind_one]))

/-! ## Square pushes preserve calls and distances -/

omit [HasCellAction]

open ShiftedLattice

variable {x x' y y' : Presentation.Cell W X} {M : Mats X.toFrame X}

lemma call_square (h : Pushes x y M) (k : Pushes x' y' M) :
    call y y' = call x x' := by
  choose N hn using (fun i => (h.surj i).right)
  have e i : N i * M i = 1 := mul_eq_one_comm.mp (hn i)
  funext s
  exact le_antisymm (by simpa using h.call_le k s)
    (by simpa using (h.inverse e).call_le (k.inverse e) s)

lemma dist_square (h : Pushes x y M) (k : Pushes x' y' M) :
    dist y y' = dist x x' := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, Priced.dist_sq, Priced.dist_sq,
    call_square h k, call_square k h]

lemma displacement (h : Pushes x y M) (f : BoundedSurj W.thermalScale X X M B) :
    dist x y ≤ 2 * dist x (cellO W X) + B := by
  have t := dist_square h (f.pushes (cellO W X))
  linear_combination dist_triangle x (cellO W X) y +
    dist_triangle (cellO W X) (f.push (cellO W X)) y +
    f.strip_origin.symm.dist_le +
    dist_comm (f.push (cellO W X)) y + t

lemma intertwines {A J : ThermalReg W.thermalScale} {u : Presentation.Cell W X} {v : Presentation.Cell W Y}
    {u' : Presentation.Cell W A} {v' : Presentation.Cell W J}
    {F : Mats Y.toFrame X} {N : Mats J.toFrame A}
    {i : Mats A.toFrame X} {o : Mats J.toFrame Y}
    (h : Pushes u v F) (k : Pushes u' v' N)
    (e : ∀ j, N j * i j = o j * F j)
    (s : Sends u u' i) : Sends v v' o :=
  h.out ((s.trans k.sends).congr e)

/-- Send the whole term by the same matrix. -/
lemma sends_read {α : Type*} (T : Term α) {u : α → Presentation.Cell W X} {v : α → Presentation.Cell W Y}
    {F : Mats Y.toFrame X} (s : ∀ i ∈ T.support, Sends (u i) (v i) F) :
    Sends (T.read u) (T.read v) F := by
  induction T with
  | leaf a t => exact (s a (by simp)).shift t
  | sup _ _ l r =>
    exact (l fun _ i => s _ (by simp [i])).sup (r fun _ i => s _ (by simp [i]))
  | inf _ _ l r =>
    exact (l fun _ i => s _ (by simp [i])).inf (r fun _ i => s _ (by simp [i]))

end OAI.NumberTheory.Transcendence.Schanuel.Winding

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ModeTests.Coordinates
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Calibration Presentation Window Filter ShiftedLattice Matrix

section Slot

variable {P : ℕ} [NeZero P] (j : Fin P)
    (m : ℕ → ℕ) [∀ i, NeZero (m i)] (X : Frame ℕ)

private lemma adj {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    {f : B → A} (hf : Function.Injective f) :
    CanPull (rd f)ᴴ := by
  convert CanPull.cols hf using 1
  ext i j
  rw [rd_adjoint_apply]
  simp [Matrix.one_apply,eq_comm]

lemma CanPull.blot (b : ℕ) : CanPull (Window.blot j m X b) := by
  rw [Window.blot,Window.cut,←conjTranspose_one,←conjTranspose_kronecker,rd_tensor]
  exact adj ((seat_inj ..).prodMap Function.injective_id)

omit [NeZero P] in
lemma CanPush.read (b : ℕ) : CanPush (Window.read j m X b) := by
  rw [Window.read,see,rd_tensor]
  exact CanPush.rows ((slot_inj ..).prodMap Function.injective_id)

end Slot

def DistanceTest.unroll (X : Rack) (r : ℕ → ℝ)
    (width : ℕ → ℕ → ℕ) [∀ n b, NeZero (width n b)] :
    DistanceTest (Modes X width) where
  mat n b := ModeTests.unroll (r n) (width n b) (X n b)
  surj _ _ := surj_unroll _ _

variable [Sound] {p : Plan} {f : SelectedScales p} {D : Dim}
    (X : Rack) (r : ℕ → ℝ)
    (P : ℕ → ℕ) (m : ℕ → ℕ → ℕ)
    [∀ n, NeZero (P n)] [∀ n b, NeZero (m n b)]
    (j : ∀ n, Fin (P n))

def DistanceTest.slot : DistanceTest (Modes X m) where
  mat n b := diagonal fun i => mark (r n) (port (j n) (m n b) i.1)
  surj _ _ := surj_mark _ _

lemma Reads.slot {d : ℕ → Bulk ℕ}
    {x : Wave f d (fun n => Modes X (full P m) n)}
    (hx : Reads f D d _ x) :
    Reads f D d (fun n => Modes X m n)
      (fun i s => latRun (m := m _) (X := X _) (j _) (x i s)) :=
  (hx.pull _ _ (fun n => blot_inj (j n) (m n) (X n)) (fun _ _ => CanPull.blot ..)).push
    _ _ (fun n => read_surj (j n) (m n) (X n)) (fun _ _ => CanPush.read ..)

lemma Tuned.slot {x : On f (Modes X (full P m))}
    (hx : Tuned f D _ (DistanceTest.unroll X r _) x)
    (y : On f (Modes X m))
    (Fits : ∀ i s, (f.env i s).Fits (Modes X (full P m) (f.n i)).bulk
      (Modes X m (f.n i)).bulk)
    (he : ∀ i s t,
      latRun (m := m _) (X := X _) (j (f.n i)) ((shift (x i s).val t).rescale (Fits i s)) =
        shift (y i s).val t) :
    Tuned f D _ (DistanceTest.slot X r P m j) y := by
  intro t
  refine (((hx t).rescale Fits).slot X P m j).congr (.of_forall fun i s => ?_)
  rw [← he, Lat.rescale_push]
  exact latRun_diagonal (s := fun _ a => mark (r (f.n i)) a.1) _ _
    (fun _ _ => mark_ne_zero _ _)

omit [Sound] in
lemma dim_modes (n b : ℕ) :
    (Modes X m).dim n b = m n b * X.dim n b := by
  rw [← rack_dim]
  exact Rack.dim_prod (fun k => rack (m k)) X n b

omit [Sound] in
lemma Signal.slot (hf : Matched f) (hx : p.Sized X)
    (hp : ∀ᶠ n in p.U, (P n : ℝ) ≤ 2 * p.h n ^ 3)
    (hm : p.Fits (fun n b => m n b)) :
    Signal f (Modes X (full P m)).dim (fun n => (Modes X m n).bulk) where
  matched := hf
  fits := by
    apply (((Plan.Fits.constCloud (fun n => P n)).mul hm).mul hx.fits).congr
    refine .of_forall fun n => .of_forall fun b => ?_
    rw [dim_modes,full,Nat.cast_mul]
  ratio := by
    filter_upwards [hp] with n hn
    refine .of_forall fun b => ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right hn (Rack.dim_pos (Modes X m) n b).le)
    rw [dim_modes,dim_modes,full,Nat.cast_mul,mul_assoc]

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Winding.Center
section

/-!
# Recovering the center of a disk

Interface for the estimate of §K.4 of the Schanuel manuscript.
This is a single-cloud statement; arithmetic control of the readings on
each side of specialization is separate. Uses cloud, stabilization
and disk interfaces.
-/

noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Winding

open Filter ShiftedLattice Presentation Circuit Disk CAT Window

section
variable {ι : Type} {W : Env ι}
variable [Sound] [HasCellAction] [Stabilize.{1,1}] [HasSystem] [AtHeat W]
variable {X : ThermalReg W.thermalScale}

/-- Disk hypotheses at two radii:

* `G` a W-disk, bounded in strip L about some fixed point throughout.
* On the inner circle of radius exp(−v), `G` stays close to its center.
* On the outer circle of radius exp(−u), `G` is modeled accurately by
  the reading. Note: the radius for gate evaluation is part of the reading,
  not necessarily the disk radius.
-/
structure Tracks (G : ℂ → Stable (Presentation.Cell W) X) (S : ModeSeries W X) (u v L ε : ℝ) : Prop where
  hol : WHolo G (Metric.closedBall 0 1)
  bounded : ∃ D, ∀ z, ‖z‖ ≤ 1 → Strip (G z) D L
  inner : ∀ z, ‖z‖ = Real.exp (-v) → dist (G z) (G 0) ≤ ε
  outer : ∀ θ : ι → Circle, dist (G ((Real.exp (-u) : ℂ) * (limUnder W.U θ : Circle)))
    (Stable.pure (S.point θ)) ≤ ε

end

universe v

/-- The nilpotent sampling estimate. Under

* width conditions (`P` windows, `m` slots each),
* term budget (bounded gates, thin relative to the *total* number of slots),
* disk hypotheses at two radii,

**the middle innovation in the nilpotent reading approximates the disk
center, repeated to window width.**

Assembly node.
-/
class Recovery : Prop where
  estimate {ι : Type} {W : Env ι}
    [Sound] [HasCellAction] [Stabilize.{1,1}] [HasSystem] [AtHeat W]
    {X : ThermalReg W.thermalScale}
    {P : ℕ} [NeZero P] {m : ι → ℕ} [∀ i, NeZero (m i)] {u v₀ L ε B a : ℝ}
    {G : ℂ → Stable (Presentation.Cell W) X} {S : ModeSeries.{v} W X}
    (width : WidthOK W.thermalScale P m u v₀ L ε)
    (tuned : S.Tuned (length P m) ε B a)
    (tracks : Tracks G S u v₀ L ε)
    {p : Fin P} (hp : p.val = P/2) :
    dist ((Wiring.pack (Stable.pure (cellO W (modes W m))) (G 0)))
      (Stable.pure (scan p (S.nil (length P m)))) ≤ 1000*ε

end OAI.NumberTheory.Transcendence.Schanuel.Winding

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ModeTests.Expressions
section

/-! # The arithmetic expressions in mode coordinates (§K5)

`ModeExpr`: arrays built from snug wires wound by arithmetic gates,
lattice operations and shifts. A gate here is the `Winding.wind`
(nilpotent-shift) matrix at the indicated radius with sampled
coefficient embedding. The family over SelectedScales is essential; all
expression formation (including shifts, gate families and layouts)
is prescribed.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Calibration Presentation Circuit Window Filter

abbrev repeatVac [Sound] [HasCellAction] {W : Env ℕ} {X : ThermalReg W.thermalScale}
    (d : ℕ → ℕ) [∀ b, NeZero (d b)] (y : Presentation.Cell W X) :=
  (Wiring.pack (cellO W ((rack d).post _)) y)

inductive ModeExpr [Sound] [HasCellAction] {p : Plan} (f : SelectedScales p) (w : Waist p) (X : Rack)
    (r : ℕ → ℝ) (width : ℕ → ℕ → ℕ) [∀ n b, NeZero (width n b)] :
    On f (Modes X width) → Prop where
  | sup {x y}
      (hx : ModeExpr f w X r width x)
      (hy : ModeExpr f w X r width y) :
      ModeExpr f w X r width (fun i s => x i s ⊔ y i s)
  | inf {x y}
      (hx : ModeExpr f w X r width x)
      (hy : ModeExpr f w X r width y) :
      ModeExpr f w X r width (fun i s => x i s ⊓ y i s)
  | shift {x} (hx : ModeExpr f w X r width x) (a : ℝ) :
      ModeExpr f w X r width (fun i s => ShiftedLattice.shift (x i s) a)
  | congr {x y} (hx : ModeExpr f w X r width x)
      (h : ∀ᶠ i in f.V, ∀ s, x i s = y i s) :
      ModeExpr f w X r width y
  | wire (x : On f (Modes X width))
      (L : Pairing.LayoutFamily X) (g : Pairing.Program X)
      (hs : Pairing.BoundedLayout p X L) (hu : Pairing.Usable w X g)
      (h : ∀ᶠ i in f.V, ∀ s,
        ∃ y : Presentation.Cell (f.env i s) (X.post p (f.n i)),
          y.Play (fun b => .pulse (L (f.n i) b)) ∧
          Pushes (repeatVac (width (f.n i)) y) (x i s)
            (fun b => Winding.wind (r (f.n i)) (width (f.n i) b)
              (Pairing.PolyGate.conj (f.σ i s b) (g (f.n i) b)).val)) :
      ModeExpr f w X r width x

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Winding.Support
section

/-!
# Feeding a support to the bank of modes

Take the pad supplied by the disk theory for `Tracks`, on a register
with a spectator. Also obtain its Fourier roll-up, the feed. Record
how the feed inherits the volume-deficit estimate on a grid against
a comparison. On the outer radius use the cyclic reading; on the inner
use the repeated center.
-/

noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Winding
open Presentation Batch Circuit Disk CAT Window ShiftedLattice Filter Topology Metric

variable {ι : Type} {W : Env ι} [Sound] [HasCellAction] {A X : ThermalReg W.thermalScale}
variable (n : ι → ℕ) [∀ i, NeZero (n i)] (S : Pad W X)

abbrev Live (z : ι → ℂ) : Prop := ∀ i, ‖z i‖ ≤ 1

omit [Sound] [HasCellAction] in
lemma live_zero : Live (0 : ι → ℂ) := by simp [Live]

omit [Sound] [HasCellAction] in
lemma Live.fieldSample {z : ι → ℂ} (hz : Live z) (j : Coord n) :
    Live (fieldSample z j) :=
  fun i => (norm_fieldSample _ _ i).trans_le (hz i)

omit [HasCellAction] in
lemma boundedSurj_bank {z : ι → ℂ} (hz : Live z) :
    BoundedSurj W.thermalScale ((rack n).prod S.src) ((rack n).prod X)
      (fun i => bank (S.mat i) (n i) (z i)) S.cost :=
  boundedSurj_spin fun j => S.boundedSurj (fieldSample z j) (hz.fieldSample n j)

/-- Roll-up of a pad. -/
def feed : Pad W ((GateSystem.pair (modes W n) X)) where
  val z := takeImage _ (motif n S.x) fun i => bank (S.mat i) (n i) (z i)
  src := (GateSystem.pair (modes W n) S.src)
  x := motif n S.x
  mat i := bank (S.mat i) (n i)
  hol i a b := by
    simp_rw [bank, spin_apply, Matrix.mul_apply (N := ((dft (n i)).conjTranspose)),
      Matrix.mul_diagonal]
    apply Finset.analyticOnNhd_fun_sum
    intro j _
    exact (analyticOnNhd_const.mul ((S.hol i a.2 b.2).comp
      (analyticOnNhd_id.mul analyticOnNhd_const)
      (fun z hz => by simpa using hz))).mul analyticOnNhd_const
  cost := S.cost
  boundedSurj _ := boundedSurj_bank n S
  pushes _ hz := pushes_takeImage (boundedSurj_bank n S hz) _

lemma feed_pushes {z : ι → ℂ} (hz : Live z) :
    Pushes (motif n S.x) (feed n S z) (fun i => bank (S.mat i) (n i) (z i)) :=
  (feed n S).pushes z hz

lemma feed_grid {z : ι → ℂ} (hz : Live z) :
    Grid n (fun j => S (fieldSample z j)) (feed n S z) :=
  (Grid.constant n S.x).pushes (fun i k => S.mat i (z i * sample k))
    (fun j => S.pushes (fieldSample z j) (hz.fieldSample n j))
    (feed_pushes n S hz)

variable {n}

lemma feed_zero (hc : Cheap W.toPace (rack n)) :
    feed n S 0 = motif n (S 0) := by
  rw [← strip_zero (H := ℝ)]
  exact (feed_grid n S live_zero).strip (Grid.constant ..) hc fun j => by
    apply strip_zero.mpr
    apply congrArg
    funext i
    simp [fieldSample]

/-- Uniform thermal box for a pad. -/
def Box (S : Pad W X) (F : Presentation.Cell W X) (L : ℝ) : Prop :=
  ∀ {z}, Live z → Strip (S z) F (2*L)

variable {S} {F : Presentation.Cell W X} {L t ε : ℝ} {z : ι → ℂ}

lemma Box.feed (h : Box S F L) (hc : Cheap W.toPace (rack n)) :
    Box (feed n S) (motif n F) L :=
  fun hz => (feed_grid n S hz).strip (Grid.constant ..) hc fun j => h (hz.fieldSample n j)

lemma Box.feed_center (h : Box S F L) (hc : Cheap W.toPace (rack n))
    (hz : Live z) : Strip (Winding.feed n S z) (motif n (S 0)) (4*L) := by
  rw [← feed_zero S hc, show 4*L = 2*L + 2*L by ring]
  exact (h.feed hc hz).trans (h.feed hc live_zero).symm

abbrev radius (t : ℝ) := Real.exp (-t)

abbrev clipPoint (t : ℝ) (p : Circle) : ℂ := (radius t : ℂ) * p

omit [Sound] [HasCellAction] in
lemma norm_clipPoint (p : Circle) : ‖clipPoint t p‖ = radius t := by
  rw [clipPoint, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
    Circle.norm_coe, mul_one]

omit [Sound] [HasCellAction] in
lemma radius_lt (ht : 0 < t) : radius t < 1 :=
  Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)

/-- Feeding faces the positive axis and attains central volume here. -/
structure Peak (n : ι → ℕ) [∀ i, NeZero (n i)] (S : Pad W X) (t : ℝ)
    (z : ι → ℂ) : Prop where
  pos : 0 < t
  norm (i : ι) : ‖z i‖ = radius t
  faces : Tendsto z W.U (𝓝 (radius t : ℂ))
  high : vol (S 0) ≤ vol (feed n S z)

lemma Peak.live (h : Peak n S t z) : Live z :=
  fun i => (h.norm i).trans_le (radius_lt h.pos).le

lemma Peak.ne_zero (h : Peak n S t z) (i) : z i ≠ 0 :=
  norm_ne_zero_iff.mp ((h.norm i).trans_ne (Real.exp_pos _).ne')

lemma Peak.of_radius (ht : 0 < t) (hc : Cheap W.toPace (rack n)) (hn : Tendsto n W.U atTop)
    (hz : ∀ i, ‖z i‖ = radius t) (hv : vol (feed n S 0) ≤ vol (feed n S z)) :
    ∃ z₁, Peak n S t z₁ := by
  obtain ⟨z₁, h₁, k, e⟩ := face_volume (S := S.val) (Y := (feed n S).val)
    (Real.exp_pos _) (fun _ h => feed_grid n S fun i => (h i).trans_le (radius_lt ht).le)
    hc hn z hz
  rw [feed_zero S hc, vol_motif, e] at hv
  exact ⟨z₁, ht, h₁, k, hv⟩

variable [Stabilize.{1,1}] [HasSystem] [AtHeat W]

/-- Support estimates for a disk. -/
structure Lines (S : Pad W X) (H : ℂ → Stable (Presentation.Cell W) X) (L ε : ℝ) : Prop where
  hol : WHolo H (closedBall (0 : ℂ) 1)
  L_ge : 1 ≤ L
  pos : 0 < ε
  center : vol (H 0) - ε^2/(16*L) ≤ vol (S 0)
  bound {z : ι → ℂ} (hz : Live z) {ζ : ℂ} (hζ : ‖ζ‖ < 1)
    (hzζ : Tendsto z W.U (𝓝 ζ)) :
    dist (Stable.pure (S z)) (H ζ)^2 ≤ 8*L * (vol (H ζ) - vol (S z)) + ε^2/(16*L)

variable {H : ℂ → Stable (Presentation.Cell W) X}

/-- Shift to extended register. -/
abbrev extendDisk {B : ThermalReg W.thermalScale} (G : ℂ → Stable (Presentation.Cell W) A) (b : Presentation.Cell W B)
    (ζ : ℂ) : Stable (Presentation.Cell W) ((GateSystem.pair A B)) :=
  (Wiring.pack (G ζ) (Stable.pure b))

theorem Tracks.obtain_pad {G : ℂ → Stable (Presentation.Cell W) A} {T : ModeSeries W A} {u v : ℝ}
    (k : Tracks G T u v L ε) (hL : 1 ≤ L) (hε : 0 < ε) :
    ∃ (B : ThermalReg W.thermalScale) (b : Presentation.Cell W B) (S : Pad W ((GateSystem.pair A B))) (F : Presentation.Cell W ((GateSystem.pair A B))),
      Box S F L ∧ Lines S (extendDisk G b) L ε := by
  obtain ⟨d, hd⟩ := k.bounded
  have he : 0 < ε^2/(16*L) :=
    div_pos (sq_pos_of_pos hε) (mul_pos (by norm_num) (one_pos.trans_le hL))
  obtain ⟨B,b,S,F,f,c,h⟩ := Disk.obtain_pad k.hol hL
    (fun ζ hz => hd ζ (mem_closedBall_zero_iff.mp hz)) he
  exact ⟨B,b,S,F,fun {z} => f z, k.hol.map₂ (WHolo.const _ _) PreservesInterpolation.wMap_pack,
    hL, hε, c, fun hz => h _ hz _⟩

open MeasureTheory

lemma mean_disk (k : WHolo H (closedBall (0 : ℂ) 1)) (ht : 0 < t) :
    Continuous (fun p => vol (H (clipPoint t p))) ∧
    (∫ p, vol (H (clipPoint t p)) ∂circleMeasure) = vol (H 0) := by
  have hc := k.continuousOn.comp_continuous
    (show Continuous (clipPoint t) from continuous_const.mul continuous_subtype_val)
    (fun p => mem_closedBall_zero_iff.mpr ((norm_clipPoint p).trans_le (radius_lt ht).le))
  refine ⟨continuous_vol.comp hc, ?_⟩
  let u : C(Circle, Stable (Presentation.Cell W) X) := ⟨_, hc⟩
  have hm : Set.MapsTo (fun p : ℂ => (radius t : ℂ) * p) (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := by
    intro p hp
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (radius_lt ht).le).trans
      (mem_closedBall_zero_iff.mp hp)
  refine (vol_wCenter u).symm.trans ?_
  rw [k.center _ ⟨by fun_prop, by fun_prop⟩ hm u (fun _ => rfl), mul_zero]

namespace Lines
variable (h : Lines S H L ε)
include h

lemma L_pos : 0 < L := one_pos.trans_le h.L_ge

lemma slack : ε^2 / (16*L) ≤ ε^2 / 2 :=
  div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith only [h.L_ge])

lemma center_dist : dist (Stable.pure (S 0)) (H 0) ≤ ε := by
  apply (sq_le_sq₀ dist_nonneg h.pos.le).mp
  apply (h.bound (ζ := 0) live_zero (by simp) tendsto_const_nhds).trans
  have q := (le_div_iff₀' (mul_pos (by norm_num) h.L_pos)).mp
    (sub_le_comm.mp h.center)
  linear_combination q/2 + h.slack

lemma sample {ζ : ℂ} {x : Presentation.Cell W X} (hz : Live z) (hζ : ‖ζ‖ < 1)
    (hzζ : Tendsto z W.U (𝓝 ζ)) (hx : dist (H ζ) (Stable.pure x) ≤ 2*ε) :
    dist (S z) x ^ 2 ≤ 16*L * (vol (H ζ) - vol (S z)) + 9*ε^2 := by
  have tr := dist_triangle (Stable.pure (S z)) (H ζ) (Stable.pure x)
  rw [Stable.dist_pure] at tr
  have w := pow_le_pow_left₀ dist_nonneg (tr.trans (add_le_add le_rfl hx)) 2
  linear_combination w + 2 * (h.bound hz hζ hzζ) + 2 * h.slack +
    sq_nonneg (dist (Stable.pure (S z)) (H ζ) - 2*ε)

/-- Estimate at a peak: any grid of comparison readings near enough to
the disk at the sampled phases. -/
lemma compare (hc : Cheap W.toPace (rack n)) (hn : Tendsto n W.U atTop)
    (peak : Peak n S t z)
    {x : Coord n → Presentation.Cell W X} {y : Presentation.Cell W ((GateSystem.pair (modes W n) X))} (g : Grid n x y)
    (hx : ∀ j, dist (H (clipPoint t (limUnder W.U (phases n j))))
      (Stable.pure (x j)) ≤ 2*ε) :
    dist (feed n S z) y ≤ 4*ε ∧ vol (feed n S z) ≤ vol (S 0) + ε^2/L := by
  obtain ⟨cont,avg⟩ := mean_disk h.hol peak.pos
  exact (feed_grid n S peak.live).estimate g hc hn h.L_pos h.pos.le cont
    (avg.trans_le (sub_le_iff_le_add.mp h.center)) peak.high
    (fun j => h.sample (peak.live.fieldSample n j)
      ((norm_clipPoint _).trans_lt (radius_lt peak.pos))
      (tendsto_fieldSample peak.faces j) (hx j))
end Lines

/-! ## Comparisons on a disk with spectator -/

variable {B : ThermalReg W.thermalScale} {b : Presentation.Cell W B} {R : Pad W ((GateSystem.pair A B))}
variable {G : ℂ → Stable (Presentation.Cell W) A} {T : ModeSeries W A} {u v : ℝ}

lemma Lines.inner (h : Lines R (extendDisk G b) L ε) (k : Tracks G T u v L ε)
    (hc : Cheap W.toPace (rack n)) (hn : Tendsto n W.U atTop)
    (peak : Peak n R v z) :
    dist (feed n R z) (motif n (R 0)) ≤ 4*ε ∧
    vol (feed n R z) ≤ vol (R 0) + ε^2/L := by
  refine h.compare hc hn peak (Grid.constant ..) fun j => ?_
  apply (dist_triangle _ (extendDisk G b 0) _).trans
  rw [two_mul]
  apply add_le_add
  · simp only [extendDisk, dist_pack_right]
    exact k.inner _ (norm_clipPoint _)
  · exact (dist_comm ..).trans_le h.center_dist

lemma Lines.outer (h : Lines R (extendDisk G b) L ε) (k : Tracks G T u v L ε)
    (hc : Cheap W.toPace (rack n)) (hn : Tendsto n W.U atTop)
    (peak : Peak n R u z)
    (g : Grid n (fun j => (Wiring.pack (T.point (phases n j)) b)) (adjoin (T.cyclic n) b)) :
    dist (feed n R z) (adjoin (T.cyclic n) b) ≤ 4*ε ∧
    vol (feed n R z) ≤ vol (R 0) + ε^2/L := by
  refine h.compare hc hn peak g fun j => ?_
  rw [Stable.pure_pack]
  refine le_trans ?_ (show ε ≤ 2*ε by linarith only [h.pos])
  rw [extendDisk, dist_pack_right]
  exact k.outer (phases n j)

/-- At arbitrary width, to recover center it suffices to recover the
repeated pad center in presence of spectator. -/
lemma Lines.export_dist (h : Lines R (extendDisk G b) L ε) (x : Presentation.Cell W ((GateSystem.pair (modes W n) A))) :
    dist ((Wiring.pack (Stable.pure (cellO W (modes W n))) (G 0))) (Stable.pure x) ≤
      ε + dist (adjoin x b) (motif n (R 0)) := by
  rw [← dist_pack_right _ _ (Stable.pure b), ← dist_run assocG, run_assoc,
      ← Stable.pure_pack, ← Stable.pure_run]
  apply (dist_triangle _ (Stable.pure (motif n (R 0))) _).trans
  rw [Stable.dist_pure, motif, Stable.pure_pack, dist_pack_left]
  exact add_le_add ((dist_comm ..).trans_le h.center_dist) (dist_comm ..).le

end OAI.NumberTheory.Transcendence.Schanuel.Winding

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ModeTests.Innovations
section

/-! # Packet comparison of distances of innovations (§K5)
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Calibration Presentation Window Filter Topology

/-- The innovations for a family of arrays. -/
abbrev innovation [Sound] {p : Plan} {f : SelectedScales p} {X : Rack}
    {P : ℕ → ℕ} {m : ℕ → ℕ → ℕ} [∀ n, NeZero (P n)] [∀ n b, NeZero (m n b)]
    (j : ∀ n, Fin (P n))
    (x : On f (Modes X (full P m))) :
    On f (Modes X m) :=
  fun i s => scan (W := f.env i s) (m := m (f.n i)) (X := X.post p (f.n i)) (j (f.n i))
    (x i s)

/-- Assembly specification. Given row-test matching, distances in a slot
for ribbon expressions asymptotically agree across packets. -/
class Law : Prop where
  compare {p : Plan} [Sound] [HasCellAction] (f : SelectedScales p) (w : Waist p)
      (X : Rack) (r : ℕ → ℝ)
      (P : ℕ → ℕ) (m : ℕ → ℕ → ℕ)
      [∀ n, NeZero (P n)] [∀ n b, NeZero (m n b)]
      (j : ∀ n, Fin (P n))
      (hf : Matched f) (hX : p.Sized X) (hr : ∀ n, 0 < r n)
      (hp : ∀ᶠ n in p.U, (P n : ℝ) ≤ 2 * p.h n ^ 3)
      (hm : p.Fits (fun n b => m n b))
      (x y : On f (Modes X (full P m)))
      (hx : ModeExpr f w X r (full P m) x)
      (hy : ModeExpr f w X r (full P m) y)
      (M : ℝ) (h : ∀ᶠ i in f.V, ∀ s, ShiftedLattice.Strip (x i s) (y i s) M)
      (s s' : p.P) :
    Tendsto (fun i =>
      dist (innovation j x i s) (innovation j y i s) -
      dist (innovation j x i s') (innovation j y i s')) f.V (𝓝 0)

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ModeTests.Evaluation
section

/-! # Evaluating expressions in mode coordinates (§K5)
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Calibration Presentation Circuit Window Filter

variable [Sound] [HasCellAction] [HasInterchange]

private theorem repeatVac_play {W : Env ℕ} {X : ThermalReg W.thermalScale}
    (d : ℕ → ℕ) [∀ b, NeZero (d b)] {y : Presentation.Cell W X}
    {L : ∀ b, Layout ℝ (X b)}
    (h : y.Play (fun b => .pulse (L b))) :
    (repeatVac d y).Play (fun b => .pulse (array (d b) (L b))) := by
  rw [repeatVac, Cell.pack_eq_tensor]
  refine Cell.Play.prod_pulse (L := fun _ => .atom 0 _) ?_ h
  simp only [← Gen.wire_pulse]
  exact Cell.play_cellO ..

theorem ModeExpr.tuned {p : Plan} {f : SelectedScales p} {w : Waist p} {X : Rack}
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) {d : ℕ → ℕ → ℕ} [∀ n b, NeZero (d n b)]
    {x : On f (Modes X d)}
    (hx : ModeExpr f w X r d x) :
    Tuned f (Modes X d).dim _ (DistanceTest.unroll X r d) x := by
  induction hx with
  | sup _ _ h k => exact h.sup k
  | inf _ _ h k => exact h.inf k
  | shift _ _ h => exact h.raised _
  | congr _ e h => exact h.congr e
  | wire x L g hs hu h =>
    intro t
    obtain ⟨_,_,_,hc,hg⟩ := hu
    have ha := Funded.dress p X d t r L g hs.rad hs.count hc
      (hg.mono fun _ hn => hn.mono fun _ hb => ⟨_,hb.1⟩)
    refine ⟨_,ha,?_⟩
    filter_upwards [h] with i hi s
    obtain ⟨y,hy,hp⟩ := hi s
    rw [← hp.push, Lat.rescale_self, ← (repeatVac_play (d _) hy).lat]
    exact Decode.dress (X (f.n i)) (d _) (L _) (g _)
      (fun b => Pairing.PolyGate.conj (f.σ i s b) (g _ b)) _ t _ (hr _)
      (by intros; simp [Pairing.PolyGate.conj_val]) _ (fun _ => rfl)

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Winding.Error
section

/-!
# Cost of modifying a seam

First, a general cell-level discrepancy estimate.

Suppose in registers X and Y of comparable dimension we have state pairs
(x,x') and (y,y'). A matrix p from X to Y sends x' to y'; a matrix t
from Y to X sends y to x; and 1 − tp sends x' to x. Then the cost of
growing x to include x' is bounded by the cost of growing y to include y',
with dimension factor. Indeed it is enough to grow x to contain y'
via t. This is the defect identity argument.

So if the situation holds with either ordering of the pair, we control
the full distance between x and x' by that between y and y'
(with square root of the dimension factor).

Apply to operators localized at a seam in a repeated array.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Winding

open Presentation ShiftedLattice Matrix Filter Circuit
open scoped Kronecker

variable {ι : Type} {W : Env ι} [Sound]

lemma gap_factor_lat {d : Bulk ι} {X Y : Frame ι}
    {x x' : Lat W d X} {y y' : Lat W d Y} {p : Mats Y X} {t : Mats X Y}
    (hp : x'.Arrow y' p) (ht : y.Arrow x t)
    (h : x'.Arrow x (fun i => 1 - t i * p i)) :
    gap x' x ≤ gap y' y := by
  have inj := Lat.merge_le.mp (le_refl (y'.merge x t))
  have inc : x' ≤ y'.merge x t :=
    ((h.post inj.2).add (inj.1.comp hp)).congr (.of_forall fun _ => sub_add_cancel ..)
  have fund : y' ⊓ y ≤ y'.guardAlong x t :=
    Lat.le_guardAlong.mpr ⟨inf_le_left, ht.pre inf_le_right⟩
  rw [gap, gap_eq_inf]
  rw [sub_le_iff_le_add, sub_add_eq_add_sub, le_sub_iff_add_le]
  exact ((add_le_add (vol_mono (sup_le inc inj.2)) (vol_mono fund)).trans_eq
      (y'.defect x t))

section

variable {X Y : ThermalReg W.thermalScale}
    {x x' : Presentation.Cell W X} {y y' : Presentation.Cell W Y} {p : Mats Y.toFrame X} {t : Mats X.toFrame Y}

lemma call_factor (hp : Sends x' y' p) (ht : Sends y x t)
    (h : Sends x' x (fun i => 1 - t i * p i)) {s : ℝ} (hs : 0 ≤ s) :
    call x x' s ≤ call y y' s * W.ratio Y.bulk X.bulk := by
  rw [← liftH_le (H := OAI.Analysis.RealGerm W.U), Cell.liftH_call, ← Cell.call_plate _ _ ht.peer.fits]
  rw [call, call, ← Cell.val_shift, ← Cell.plate_shift]
  have k := (h.mono le_rfl (le_shift x hs)).arrow
  rw [Lat.rescale_self] at k
  exact gap_factor_lat hp.arrow' (ht.shift s).arrow k

open MeasureTheory in
lemma dist_factor
    (ih : Sends x y p) (rh : Sends y x t)
    (ik : Sends x' y' p) (rk : Sends y' x' t)
    (h : Sends x x' (fun i => 1 - t i * p i))
    (k : Sends x' x (fun i => 1 - t i * p i)) :
    dist x x' ^ 2 ≤ dist y y' ^ 2 * W.ratio Y.bulk X.bulk := by
  rw [Priced.dist_sq, Priced.dist_sq, mul_assoc, ← integral_mul_const]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  refine setIntegral_mono_on ((integrable_call ..).add (integrable_call ..))
    (((integrable_call ..).add (integrable_call ..)).mul_const _) measurableSet_Ioi
    (fun s hs => ?_)
  have e := (Set.mem_Ioi.mp hs).le
  exact (add_le_add (call_factor ik rh k e) (call_factor ih rk h e)).trans_eq
    (add_mul ..).symm

/-- Compress displacement under a localized operation. -/
lemma dist_compress {M : Mats X.toFrame X}
    (hp : ∀ i, p i * (p i)ᴴ = 1) (hl : ∀ i, Localized (p i) (M i))
    (ih : Sends x y p) (rh : Sends y x (fun i => (p i)ᴴ))
    (h : Pushes x x' M)
    (k : Pushes y y' (fun i => compress (p i) (M i))) :
    dist x x' ^ 2 ≤ dist y y' ^ 2 * W.ratio Y.bulk X.bulk := by
  have b := (Sends.refl x).sub (ih.trans rh)
  refine dist_factor ih rh ?_ ?_ ?_ ?_
  · exact intertwines h k (fun i => ((hl i).drop (hp i)).symm) ih
  · exact intertwines k h (fun i => (hl i).includeMat (hp i)) rh
  · exact (b.trans h.sends).congr fun i => (hl i).2
  · exact h.out (b.congr fun i => (hl i).1.symm)

end

variable [HasCellAction] [HasInterchange] {A D X : ThermalReg W.thermalScale}

/-- Repeat-state arrow along a map of the repeat register. -/
lemma sends_repeat (e : ComparableDims W.thermalScale A D) {p : Mats D.toFrame A} {b : ℝ}
    (f : Fare W.thermalScale p b) (x : Presentation.Cell W X) :
    Sends ((Wiring.pack (cellO W A) x)) (shift ((Wiring.pack (cellO W D) x)) b) (fun i => p i ⊗ₖ 1) := by
  rw [← LatticeAction.shift_pack]
  exact (Sends.origin e f).pack_left x

lemma sends_repeat_zero (e : ComparableDims W.thermalScale A D) {p : Mats D.toFrame A}
    (f : Fare W.thermalScale p 0) (x : Presentation.Cell W X) :
    Sends ((Wiring.pack (cellO W A) x)) ((Wiring.pack (cellO W D) x)) (fun i => p i ⊗ₖ 1) :=
  shift_zero ((Wiring.pack (cellO W D) x)) ▸ sends_repeat e f x

lemma cost_local {p : Mats D.toFrame A} {M} {b r}
    (hp : ∀ i, p i * (p i)ᴴ = 1) (hr : 0 < r)
    (hd : Tendsto (fun i => D.dim i / A.dim i) W.U (nhds r))
    (hf : BoundedSurj W.thermalScale ((GateSystem.pair A X)).toReg ((GateSystem.pair A X)).toReg M b)
    (hl : ∀ i, Localized (p i ⊗ₖ (1 : Matrix (X i) (X i) ℂ)) (M i))
    {x : Presentation.Cell W X} {y} (h : Pushes ((Wiring.pack (cellO W A) x)) (y : Presentation.Cell W ((GateSystem.pair A X))) M) :
    dist ((Wiring.pack (cellO W A) x)) y ^ 2 ≤ (2 * dist x (cellO W X) + b)^2 * r := by
  let q : Mats ((GateSystem.pair D X)).toFrame ((GateSystem.pair A X)).toFrame := fun i => p i ⊗ₖ 1
  have hq i : q i * (q i)ᴴ = 1 := by
    dsimp only [q]
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hp, conjTranspose_one,
      Matrix.mul_one, one_kronecker_one]
  have e : ComparableDims W.thermalScale D A := .of_tendsto hr hd
  have ih := sends_repeat_zero e.symm (.orth hp) x
  have rh : Sends ((Wiring.pack (cellO W D) x)) ((Wiring.pack (cellO W A) x)) (fun i => (q i)ᴴ) :=
    (sends_repeat_zero e (Fare.orth hp).conjTranspose x).congr fun i => by
      rw [show q i = p i ⊗ₖ 1 from rfl, conjTranspose_kronecker, conjTranspose_one]
  have f := boundedSurj_compress (Y := ((GateSystem.pair D X)).toReg) hq hl hf
  obtain ⟨z,k⟩ := f.exists_push (Y := (GateSystem.pair D X)) ((Wiring.pack (cellO W D) x))
  have ratio : W.ratio ((GateSystem.pair D X)).bulk ((GateSystem.pair A X)).bulk = r := by
    apply tendsto_nhds_unique ih.peer.symm.limit
    refine hd.congr fun i => ?_
    erw [Frame.dim_prod, Frame.dim_prod, mul_div_mul_right _ _ (X.dim_pos i).ne']
  apply (dist_compress hq hl ih rh h k).trans
  rw [ratio]
  have low := displacement k f
  rw [(HasCellAction.wired W).base_pair, dist_pack_left] at low
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dist_nonneg low 2) hr.le

variable {n : ι → ℕ} [∀ i, NeZero (n i)]
variable {r a B : ℝ}

open Pairing

lemma Valid.err_seam {g : ∀ i, PolyGate (X i)}
    (h : Valid W.thermalScale X r g B) (thin : Thin W.thermalScale X g n a)
    (ha : 0 < a) (ha' : 2*a ≤ 1) (hn : Tendsto n W.U atTop)
    (x : Presentation.Cell W X) (hx : dist x (cellO W X) ≤ B) :
    dist (orbit r n g x) (wound r n g x) ^ 2 ≤ 32*a*B^2 := by
  obtain ⟨D,p,hd,hp,hl⟩ := seam thin ha ha' hn r
  obtain ⟨z,k⟩ := (h.boundedSurj_relative n).exists_push (Y := (GateSystem.pair (modes W n) X)) (motif n x)
  have e := cost_local (D := D.post W) hp (by positivity : 0 < 2*a) hd
    (h.boundedSurj_relative n) hl k
  obtain ⟨y,hy⟩ := (h.boundedSurj_loop n).exists_push (Y := (GateSystem.pair (modes W n) X)) z
  have u : wound r n g x = y :=
    (h.pushes_wound n x).unique ((k.trans hy).congr fun i => loop_relative r (n i) (g i))
  rw [u, dist_square (h.pushes_orbit n x) hy]
  apply e.trans
  have B0 := dist_nonneg.trans hx
  rw [show 32*a*B^2 = (2*B+(B+B))^2 * (2*a) by ring]
  gcongr

lemma ModeSeries.Tuned.error {S : ModeSeries W X} {ε : ℝ}
    (h : S.Tuned n ε B a) (he : 0 < ε) (he' : ε ≤ 1)
    (hn : Tendsto n W.U atTop) :
    dist (S.cyclic n) (S.nil n) ≤ 2*ε := by
  have h1 := h.a_pos
  have ha' : 2*a ≤ 1 := by
    have s : 1 ≤ (S.term.size:ℝ) := by exact_mod_cast S.term.size_pos
    have sm : a ≤ a * S.term.size * B^2 :=
      (le_mul_of_one_le_right h1.le s).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h.one_B))
    linarith only [sm, h.budget, pow_le_pow_left₀ he.le he' 2]
  apply le_of_sq_le_sq _ (by positivity)
  have t : dist (S.cyclic n) (S.nil n) ^ 2 ≤ S.term.size * (32*a*B^2) :=
    reading_error S.term fun i hi =>
      (h.valid i hi).err_seam (h.thin i hi) h1 ha' hn _ (h.bounded i hi)
  linear_combination t + 32*h.budget + 2*sq_nonneg ε

/-! ## Reading the middle -/

open Window
open scoped Matrix.Norms.L2Operator

omit [Sound] [HasCellAction] [HasInterchange] in
lemma norm_slide_le (P m : ℕ) : ‖slide P m‖ ≤ 1 := by
  let h := Nat.le_add_right (P*m) m
  let e : Fin (P*m) → Fin (P*m+m) := fun j => ⟨j.val+m, Nat.add_lt_add_right j.isLt m⟩
  have inj : Function.Injective e :=
    fun _ _ he => Fin.ext (Nat.add_right_cancel (congrArg Fin.val he))
  have eq : slide P m = (1 : Matrix _ _ ℂ).submatrix (Fin.castLE h) e := by
    ext i j
    simp [slide, e, Matrix.one_apply, Fin.ext_iff]
  rw [eq]
  exact (l2_opNorm_submatrix_le (Fin.castLE_injective _) inj _).trans l2_opNorm_one_le

variable {P : ℕ} [NeZero P] {m : ι → ℕ} [∀ i, NeZero (m i)]

lemma Valid.slide {g : ∀ i, PolyGate (X i)}
    (h : Valid W.thermalScale X r g B) (x : Presentation.Cell W X) :
    Sends (wound r (length P m) g x) (wound r (length P m) g x)
      (fun i => slide P (m i) ⊗ₖ 1) := by
  have s := h.pushes_wound (length P m) x
  have fare : Fare W.thermalScale (fun i => Window.slide P (m i)) 0 :=
    .of_bdd (.of_forall fun i => norm_slide_le P (m i))
  have t := sends_repeat_zero (A := modes W (length P m)) (.refl _) fare x
  apply intertwines s s _ t
  intro i
  exact (slide_mul_wind r (length P m i) (m i) (Window.slide P (m i))
    (fun _ _ => rfl) (g i).val).symm

lemma ModeSeries.Tuned.monotone {S : ModeSeries W X} {ε : ℝ}
    (h : S.Tuned (length P m) ε B a) :
    Monotone (fun p : Fin P => scan p (S.nil (length P m))) :=
  scan_monotone _ (sends_read _ fun i hi => (h.valid i hi).slide (S.x i))

lemma scan_adjoin {Y : ThermalReg W.thermalScale} (b : Presentation.Cell W Y)
    (z : Presentation.Cell W ((GateSystem.pair (modes W (length P m)) X))) (p : Fin P) :
    scan p (adjoin z b) = adjoin (scan p z) b :=
  scan_pack p z b

lemma ModeSeries.Tuned.monotone_adjoin {S : ModeSeries W X} {ε : ℝ}
    (h : S.Tuned (length P m) ε B a) {Y : ThermalReg W.thermalScale} (b : Presentation.Cell W Y) :
    Monotone (fun p : Fin P => scan p (adjoin (S.nil (length P m)) b)) := by
  intro p q e
  beta_reduce
  rw [scan_adjoin, scan_adjoin, adjoin, adjoin, LatticeAction.le_run, LatticeAction.le_pack_right]
  exact h.monotone e

/-! ## Cyclic reading has the expected phase grid -/

lemma Valid.orbit_grid {g : ∀ i, PolyGate (X i)}
    (h : Valid W.thermalScale X r g B) (x : Presentation.Cell W X) {Y : ThermalReg W.thermalScale} (b : Presentation.Cell W Y) :
    Grid n (fun j => (Wiring.pack (Winding.turn r (phases n j) g x) b)) (adjoin (orbit r n g x) b) := by
  let M i (j : Fin (n i)) := (Pairing.eval (r * (sample j : ℂ)) (g i)).val
  have h0 := Grid.constant n ((Wiring.pack x b))
  rw [← adjoin_motif] at h0
  refine h0.pushes (fun i j => M i j ⊗ₖ 1)
    (fun j => (h.pushes_turn (phases n j) x).pack_left b) ?_
  exact adjoin_spin M ((h.pushes_orbit n x).pack_left b)

lemma ModeSeries.Tuned.grid {S : ModeSeries W X} {ε : ℝ}
    (h : S.Tuned n ε B a) {Y : ThermalReg W.thermalScale} (b : Presentation.Cell W Y) :
    Grid n (fun j => (Wiring.pack (S.point (phases n j)) b)) (adjoin (S.cyclic n) b) :=
  Grid.spectator S.term b fun i hi => (h.valid i hi).orbit_grid (S.x i) b

end OAI.NumberTheory.Transcendence.Schanuel.Winding

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Pairing.Detection
section

/-!
# Detection proof

The arithmetic pairing on template systems detects disk centers.

1. Realize GHZ in the extension of `exprPairs` using wires, a shear and dilution.
2. Construct readers with inner-circle samples; use the recovery
   theorem for disks.
3. Use arithmetic ribbon comparison for paired terms.
-/

noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing

open Filter Presentation Circuit CAT ShiftedLattice GHZ Calibration

/-!
### GHZ by wires and shear
-/

section
variable [Sound] [HasCellAction]

lemma wire_tail {ι : Type} {W : Env ι} (T : PlaceSystem W) {X : ThermalReg W.thermalScale} (hx : X.Warm)
    (a : ℝ) {δ M : ℝ} (hM : 0 < M) (hm : 100 * (X.rate * a^2) ≤ M * δ) :
    dist (T.ghz X a a) (clip (T.ghz X a a) (basePt _) M) ≤ δ := by
  rw [show basePt _ = T.ghz X 0 0 from (T.ghz_zero X).symm]
  refine le_of_mul_le_mul_left ((decay_clip
    (T.call_decay hx le_rfl le_rfl) (T.call_decay hx le_rfl le_rfl) M).trans ?_) hM
  rw [T.dist_ghz_sq hx le_rfl le_rfl]
  exact le_trans (le_of_eq (by ring)) hm

variable [Stabilize.{1, 1}] [Disk.HasSystem]

section
variable {ι : Type} {W : Env ι} [Disk.AtHeat W] (T : PlaceSystem W) {X : ThermalReg W.thermalScale}

def seat : Seat W T.motor where
  sit := T.embed
  isometry := T.isometry_embed
  wMap := T.wMap_embed
  pack := T.embed_pack
  gate := T.embed_run
  cold := T.embed_cold

/-- Read off GHZ as one factor after taking the midpoint with the shear. -/
lemma shear_mid (hx : X.Warm) (c : ∀ b, Config (X b)) (m : unitInterval)
    (hm : (m:ℝ) = 1/2) {a b d : ℝ} (hab : a ≤ b) (hd : d = 2*b - a) :
    let g := fun s t => StateLimit.pure T.motor (T.motor.ghz X s t)
    chord ((Wiring.pack (g a a) (g d d))) (run (GHZ.shear X c) ((Wiring.pack (g a a) (g d d)))) m =
      (Wiring.pack (g a b) (run (wing X c) (g b d))) := by
  dsimp only
  simp only [← StateLimit.pure_pack, ← StateLimit.pure_run,
    ← (StateLimit.isometry_pure _).map_chord]
  apply congrArg
  apply T.injective_embed
  simp only [T.embed_chord, T.embed_run, T.embed_pack, T.embed_ghz,
    ← Stable.pure_pack, ← Stable.pure_run, ← Stable.pure_chord]
  rw [T.shear_chord hx c (by linarith) m hm.le, hm,
    show a + 1/2 * (d-a) = b by linarith,
    show d - 1/2 * (d-a) = b by linarith]

end

variable {p : Plan} {f : SelectedScales p} {X : Rack}

variable (T : ∀ i s, PlaceSystem (f.env i s)) (w : Waist p)

def seats : Seats f (canonical f T) := fun i s => seat (T i s)

variable [HasInterchange] (hf : f.Focus)

/-- Wires via layout criterion. Uniform clipping tolerance from template tails. -/
lemma wire (sx : p.Sized X) (wx : ∀ᶠ n in p.U, (X.post p n).Warm)
    (a : ℕ → ℝ) {D : ℝ} (hb : ∀ᶠ n in p.U, (X.post p n).rate * (a n)^2 ≤ D) :
    (exprPairs (seats T) w hf).Pairs X (.ghz _ _ _ a a) := by
  apply PairClass.Pairs.of_admissiblePair
  let t (n b) := a n * p.t n b
  refine ExprApprox.of_layout sx _ (fun i s => (T i s).ghz _ (a (f.n i)) (a (f.n i)))
    (.of_forall fun i s => (T i s).embed_ghz ..) (.atom t ?_) ?_ ?_
  · exact Plan.Budget.tiny (.of_forall fun n => by
      simpa only [mul_zero, abs_zero] using ((p.t_small n).const_mul (a n)).abs)
  · filter_upwards [f.eventually wx] with i hi s
    exact (T i s).play_wire hi _
  · intro δ hd
    obtain ⟨M, hM⟩ := exists_gt (max 0 (100*D / δ))
    have pm := lt_of_le_of_lt (le_max_left ..) hM
    refine ⟨M, pm.le, ?_⟩
    filter_upwards [f.eventually wx, f.eventually hb] with i hi hb s
    exact wire_tail (T i s) hi _ pm ((mul_le_mul_of_nonneg_left hb (by norm_num)).trans
      ((div_le_iff₀ hd).mp ((le_max_right ..).trans hM.le)))

/-- The full pairing criterion for GHZ from the midpoint of wires. -/
lemma pairsDyadic : (exprPairs (seats T) w hf).PairsDyadic := by
  rintro X sx dy a b ⟨D, hD⟩
  have wx := sx.warm dy
  let c n := 2*b n - a n
  have ha : ∀ᶠ n in p.U, (X.post p n).rate * (a n)^2 ≤ D := by
    filter_upwards [wx, hD] with n hx hd
    exact (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (sq_nonneg _)) hx.nonneg).trans hd.2
  have hc : ∀ᶠ n in p.U, (X.post p n).rate * (c n)^2 ≤ 5*D := by
    filter_upwards [wx, hD] with n hx hd
    apply le_trans _ (mul_le_mul_of_nonneg_left hd.2 (by norm_num))
    conv_rhs => rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hx.nonneg
    unfold c; linarith only [sq_nonneg (2*a n + b n)]
  have pack := (wire T w hf sx wx a ha).pack (wire T w hf sx wx c hc)
  let half : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
  classical
  -- a shear on good racks; otherwise identity
  let conf (n) (h : (X n).Dyadic) b := Classical.choice (h.nonempty_config b)
  let l (n) : ∀ b, (X.prod X) n b ≃ (X.prod X) n b :=
    if h : (X n).Dyadic then fun b => (conf n h b).shear else fun _ => .refl _
  let wag (n) : (GateSystem.Gate (X.post p n) (X.post p n)) :=
    if h : (X n).Dyadic then wing _ (conf n h) else idG
  let y : Family f (canonical f T) X :=
    fun i s θ => run (wag (f.n i)) (Family.ghz f (canonical f T) X b c i s θ)
  apply PairClass.fromShearMidpoint (y := y) pack (pack.perm l) half
  filter_upwards [f.eventually (wx.and hD)] with i hi s θ
  dsimp only [Family.perm, Family.run, Perm.act, Family.pack, y, Family.ghz, wag, l]
  rw [dite_eq_left hi.1.dyadic, dite_eq_left hi.1.dyadic]
  exact shear_mid (T i s) hi.1 (conf _ hi.1.dyadic) half rfl hi.2.1 rfl

end

/-!
### The nilpotent reading
-/

open scoped Topology

variable {p : Plan} {f : SelectedScales p} {w : Waist p} {X : Rack}

def innerPhases (θ : ℕ → Circle) : Phases := fun b => (true, θ b)

lemma innerPhases_tip (θ : ℕ → Circle) :
    (innerPhases θ).tip = (true, limUnder cloud θ) := by
  have h : Tendsto θ cloud (𝓝 (limUnder cloud θ)) := (cloud.map θ).le_nhds_lim
  have hc : Tendsto (fun _ : ℕ => true) cloud (𝓝 true) := tendsto_const_nhds
  have ht := hc.prodMk_nhds h
  exact tendsto_nhds_unique (Phases.tendsto_tip (innerPhases θ)) ht

/-- Physical radius of the inner sample circle. -/
def innerRad (w : Waist p) (n : ℕ) : ℝ := Real.exp (- w.S n)

lemma Scene.valid {g : Program X} {α : ℝ} {i s} (h : Scene f w X g α i s) :
    Winding.Valid (p.sky (f.n i)) (X (f.n i)) (innerRad w (f.n i)) (via f X g i s) 1 := by
  refine Winding.Valid.iff_fare.mpr fun θ => ?_
  have hz b : ‖(innerRad w (f.n i) : ℂ) * (θ b : ℂ)‖ ≤ 1 := by
    rw [innerRad, ← Phase.z_true]
    exact Phase.norm_z_le_one (w.S_pos _).le _
  exact ⟨.of_bound (h.mono fun b hb => hb.1.norm _ (hz b)),
    .of_bound (h.mono fun b hb => hb.2.norm _ (hz b))⟩

lemma Scene.thin {g : Program X} {α : ℝ} {i s} (h : Scene f w X g α i s) :
    Winding.Thin (p.sky (f.n i)) (X (f.n i)) (via f X g i s) (Width.total w (f.n i)) α :=
  h.mono fun _ hb x y => ⟨hb.1.degree x y, hb.2.degree x y⟩

open Width

lemma widthOK (w : Waist p) {ε c L : ℝ} (hp : 0 < ε) (he : ε ≤ 1)
    (hc : 1 ≤ c) (hl : 1 ≤ L) :
    ∀ᶠ n in p.U,
      Winding.WidthOK (p.sky n) (blocks p n) (span w n) (w.S n / 5) (c * p.K n) L ε := by
  filter_upwards [narrow w (show 0 < ε^2/L by positivity) c, long_enough w (1000 * L^3/ε^2)]
    with n hs hn
  have hu : 0 < w.S n / 5 := div_pos (w.S_pos n) (by norm_num)
  exact ⟨hu, by nlinarith [w.S_lt n], hl, hp, he, hs, .of_forall hn⟩

def middle (p : Plan) (n : ℕ) : Fin (blocks p n) :=
  ⟨_ / 2, Nat.div_lt_self (NeZero.pos _) (by decide)⟩

section
variable [Sound] [HasCellAction]

/-- Encoding for disk recovery. -/
def Expr.song (u : Expr f w X) (i : f.I) (s : p.P) :
    Winding.ModeSeries.{1} (f.env i s) (X.post p (f.n i)) :=
  ⟨_, innerRad w (f.n i), fun a => a.input i s, fun a => via f X a.gate i s, u.term⟩

/-- Tune the degree fraction budget using the entire support. -/
lemma Expr.song_tuned (u : Expr f w X) (hf : f.Focus) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in f.V, ∀ s, ∃ B a, (u.song i s).Tuned (total w (f.n i)) ε B a := by
  have h : ∀ᶠ B in atTop, ∀ a ∈ u.term.support,
      ∀ᶠ i in f.V, ∀ s, dist (a.input i s) (basePt _) ≤ B := by
    rw [Finset.eventually_all]
    intro a _
    obtain ⟨A, ha⟩ := a.bound
    filter_upwards [eventually_ge_atTop A] with _ hb
    exact ha.mono fun _ i s => (i s).trans hb
  obtain ⟨B, hb, h⟩ := ((eventually_ge_atTop 1).and h).exists
  rw [← Finset.eventually_all] at h
  have pos := u.term.size_pos
  let d := ε^2/16 / (u.term.size * B^2)
  have hd : 0 < d := by unfold d; positivity
  have cost : d * u.term.size * B^2 ≤ ε^2/16 := by
    rw [mul_assoc]
    exact (div_mul_cancel₀ _ (by positivity)).le
  have k : ∀ᶠ i in f.V, ∀ a ∈ u.term.support, ∀ s, Scene f w X a.gate d i s :=
    u.term.support.eventually_all.mpr fun a _ => a.binds.1.scene hf hd
  filter_upwards [h, k] with i hi ki s
  exact ⟨B, d, hb, hd, cost, fun a m => hi a m s,
    fun a m => (ki a m s).valid.mono hb, fun a m => (ki a m s).thin⟩

/-- Gate evaluation at phases agrees with the atom realization. -/
lemma Atom.turn_eq (a : Atom f w X) (hf : f.Focus) :
    ∀ᶠ i in f.V, ∀ s θ,
      Winding.turn (innerRad w (f.n i)) θ (via f X a.gate i s) (a.input i s) =
        a.val i s (innerPhases θ) := by
  filter_upwards [a.binds.1.scene hf zero_lt_one, a.binds.agreement] with i hi ki s θ
  apply Winding.Valid.turn_eq_run (hi s).valid
  exact (ki s (innerPhases θ)).mono fun b hb => hb.trans (by
    unfold evalAt innerPhases innerRad
    rw [Phase.z_true])

lemma Expr.song_point (u : Expr f w X) (hf : f.Focus) :
    ∀ᶠ i in f.V, ∀ s θ, (u.song i s).point θ = u.sample i s (innerPhases θ) := by
  filter_upwards [u.term.support.eventually_all.mpr fun a _ => a.turn_eq hf] with i hi s θ
  exact Term.interp_congr _ fun a m => hi a m s θ

def Atom.roll (a : Atom f w X) (i : f.I) (s : p.P) :
    Presentation.Cell (f.env i s) ((GateSystem.pair (Window.beltP (blocks p (f.n i)) (span w (f.n i))) (X.post p (f.n i)))) :=
  Winding.wound (innerRad w (f.n i)) (total w (f.n i)) (via f X a.gate i s) (a.input i s)

/-- All modes; nilpotent version. -/
def Expr.roll (u : Expr f w X) (i : f.I) (s : p.P) :
    Presentation.Cell (f.env i s) ((GateSystem.pair (Window.beltP (blocks p (f.n i)) (span w (f.n i))) (X.post p (f.n i)))) :=
  u.term.read (fun a => a.roll i s)

lemma Expr.strip_roll (u v : Expr f w X) (i : f.I) (s : p.P) :
    Strip (u.roll i s) (v.roll i s) (u.width + v.width) :=
  (u.sealed.strip (fun a => a.roll i s)).trans (v.sealed.strip (fun a => a.roll i s)).symm

/-- The reading of a single expression: middle-window innovation. -/
def Expr.slot (u : Expr f w X) (i : f.I) (s : p.P) :
    Presentation.Cell (f.env i s) ((GateSystem.pair (Window.rackP (span w (f.n i))) (X.post p (f.n i)))) :=
  Window.scan (middle p (f.n i)) (u.roll i s)

def reading (u v : Expr f w X) (i : f.I) (s : p.P) : ℝ :=
  dist (u.slot i s) (v.slot i s)

section
variable [Stabilize.{1, 1}] [Disk.HasSystem] [Winding.Recovery.{1}]

lemma estimate (u : Expr f w X) (hf : f.Focus) {ε c : ℝ}
    (hp : 0 < ε) (he : ε ≤ 1) (hc : 1 ≤ c) :
    ∀ᶠ i in f.V, ∀ s G, Fit u ε (c * p.K (f.n i)) i s G →
      dist ((Wiring.pack (Stable.pure (cellO (f.env i s) (Window.rackP (span w (f.n i))))) (G 0)))
        (Stable.pure (u.slot i s)) ≤ 1000 * ε := by
  filter_upwards [u.song_tuned hf hp, u.song_point hf,
      f.eventually (widthOK w hp he hc (le_max_right u.width 1))]
    with i tuned pt ok s G fit
  obtain ⟨B, a, t⟩ := tuned s
  refine Winding.Recovery.estimate (p := middle p (f.n i)) ok t ?_ rfl
  refine ⟨fit.hol, ⟨_, fun z _ => (fit.strip z).mono (le_max_left ..)⟩,
    fun z h => fit.calm z h.le, fun θ => ?_⟩
  rw [pt s]
  simpa only [innerPhases_tip, Phase.shrink_true] using fit.sample (innerPhases θ)

lemma reads (u v : Expr f w X) (hf : f.Focus) :
    Reads u v (reading u v) := by
  intro ε c hp he hc
  filter_upwards [estimate u hf hp he hc, estimate v hf hp he hc] with i hi ki s G H g h
  have d := (dist_dist_dist_le ..).trans (add_le_add (hi s G g) (ki s H h))
  rw [dist_pack_left, Stable.dist_pure] at d
  exact d.trans_eq (by ring)

end

/-!
### Arithmetic comparison
-/

open ModeTests

lemma Atom.ribbon (a : Atom f w X) (hf : f.Focus) :
    ModeExpr f w X (innerRad w) (total w) a.roll := by
  refine ModeExpr.wire _ _ _ a.snug a.binds.1 ?_
  filter_upwards [a.plays, a.binds.1.scene hf zero_lt_one] with i hi ki s
  exact ⟨_, hi s, (ki s).valid.pushes_wound _ _⟩

lemma ribbon (hf : f.Focus) (u : Term (Atom f w X)) :
    ModeExpr f w X (innerRad w) (total w) (fun i s => u.read (fun a => a.roll i s)) := by
  induction u with
  | leaf a t => exact (a.ribbon hf).shift t
  | sup _ _ h k => exact h.sup k
  | inf _ _ h k => exact h.inf k

variable [Law]

lemma sync (u v : Expr f w X) (sx : p.Sized X) (hf : f.Focus) (hm : Matched f) :
    Sync f (reading u v) := by
  intro ε he
  refine eventually_all.mpr fun s => eventually_all.mpr fun t => ?_
  have ht : Tendsto (fun i => reading u v i s - reading u v i t) f.V (𝓝 0) :=
    Law.compare f w X (innerRad w) (blocks p) (span w) (middle p)
      hm sx (fun _ => Real.exp_pos _) (.of_forall blocks_le) (span_fits w)
      u.roll v.roll (ribbon hf u.term) (ribbon hf v.term)
      _ (.of_forall (u.strip_roll v)) s t
  filter_upwards [ht.eventually (Metric.closedBall_mem_nhds _ he)] with x hx
  simpa only [Real.dist_eq, sub_zero] using hx

variable [Stabilize.{1, 1}] [Disk.HasSystem] [Winding.Recovery.{1}]

lemma readers (w : Waist p) (hf : f.Focus) (hm : Matched f) :
    Readers f w :=
  fun _ sx u v => ⟨_, sync u v sx hf hm, reads u v hf⟩

end

theorem ClosedPairs.Universal.of_estimates
    [HasInterchange] [ModeTests.Law] [Winding.Recovery.{1}] : ClosedPairs.Universal := by
  intro _ _ _ _ p f hf hm T w
  exact ⟨_, (readers w hf hm).detect (pairsDyadic T w hf)⟩

end OAI.NumberTheory.Transcendence.Schanuel.Pairing

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ModeTests.Comparison
section

/-! # Proof of packet comparison (§K5)
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Calibration Presentation Window Filter ShiftedLattice

theorem Law.of_estimates [HasInterchange] : Law := by
  constructor
  intro p _ _ f w X r P m _ _ j hf hX hr hp hm x y hx hy M h s s'

  have tune (z : On f (Modes X (full P m))) (hz : ModeExpr f w X r (full P m) z) :
      Tuned f (Modes X (full P m)).dim _ (DistanceTest.slot X r P m j) (innovation j z) := by
    refine (hz.tuned hr).slot X r P m j _ (fun i _ =>
      (scan_peer (P (f.n i)) (m (f.n i)) (X.post p (f.n i))).fits) ?_
    intro i s t
    unfold innovation
    rw [← Cell.val_shift, ← Cell.val_shift, ← scan_shift, scan_val]
    rfl

  refine Tuned.distance (Signal.slot X P m hf hX hp hm)
    (tune x hx) (tune y hy) (M := M) ?_ s s'
  exact h.mono fun i hi t => (scan_flag (W := f.env i t) (m := m (f.n i))
    (X := X.post p (f.n i))).strip (hi t) (j (f.n i))

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Winding.Recovery
section

/-!
# Finishing the center recovery estimate

We give three applications of the maximum principle:

1. Find a point attaining at least central volume for a feed.
2. Keep wrapped tail below a fixed thermal bound.
3. Lower-bound volume by center volume for a lower-bounded landing of the
   triangular part at one. This applies in particular to meets of such landings.

Then the two-radius comparison follows by dropping the wrap in sufficiently
protected windows to construct the landings.
-/

noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Winding
open Presentation Batch Circuit Disk Window ShiftedLattice Filter Metric Matrix
open scoped Kronecker

section

variable {ι : Type} {W : Env ι} [Sound] [HasCellAction] {X Y : ThermalReg W.thermalScale}
variable {n : ι → ℕ} [∀ i, NeZero (n i)] {S : Pad W X}
variable {z : ι → ℂ} {t : ℝ}

/-- High volume possible facing the positive axis. -/
lemma obtain_peak (S : Pad W X) (ht : 0 < t)
    (hc : Cheap W.toPace (rack n)) (hn : Tendsto n W.U atTop) :
    ∃ z, Peak n S t z := by
  obtain ⟨z,hz,v⟩ := (feed n S).vol_max
    (fun _ => Real.exp_pos _) (fun _ => (radius_lt ht).le)
  exact Peak.of_radius ht hc hn hz (v 0 (fun _ => by simp [Real.exp_nonneg]))

section
omit [Sound] [HasCellAction]

/-- On circle. -/
def Rim (z : ι → ℂ) : Prop := ∀ i, ‖z i‖ = 1

lemma Rim.live (h : Rim z) : Live z := fun i => (h i).le

lemma Rim.ne (h : Rim z) (i) : z i ≠ 0 :=
  norm_ne_zero_iff.mp ((h i).trans_ne one_ne_zero)

lemma Rim.inv (h : Rim z) : Rim z⁻¹ := by
  intro i
  rw [Pi.inv_apply, norm_inv, h, inv_one]

lemma twist_unitary {c : ℂ} (h : ‖c‖ = 1) (q : ℕ) :
    twist q c * (twist q c)ᴴ = 1 := by
  rw [twist, diagonal_conjTranspose, diagonal_mul_diagonal]
  simp [← mul_pow, Complex.mul_conj', h]

lemma Live.twist_fare (h : Live z) (n : ι → ℕ) (w : ThermalScale ι) :
    Fare w (fun i => twist (n i) (z i)) 0 :=
  .of_bdd (.of_forall fun i => norm_twist_le_one (h i))

end

/-! ### A volume maximum principle with floor -/

omit [HasCellAction] in
/-- Analytic matrices, pushing `x` to `y` at center; suppose at each
circle point the image fits in a cell also containing a fixed floor
and of volume ≤ v. Then center has volume ≤ v. -/
lemma vol_max_floor
    {M : ∀ i, ℂ → Matrix (Y i) (X i) ℂ}
    (hd : ∀ i j k, DiffContOnCl ℂ (fun z => M i z j k) (ball 0 1))
    {x : Presentation.Cell W X} {y : Presentation.Cell W Y} {v : ℝ}
    (center : Pushes x y (fun i => M i 0))
    (a : Presentation.Cell W Y)
    (bd : ∀ z : ι → ℂ, Rim z →
      ∃ b, Sends x b (fun i => M i (z i)) ∧ a ≤ b ∧ vol b ≤ v) :
    vol y ≤ v := by
  obtain ⟨z,hz,k⟩ := max_merge (fun _ => one_pos) (x.val.rescale center.peer.fits) a.val hd
  obtain ⟨b,s,ab,hb⟩ := bd z hz
  apply le_trans _ hb
  rw [← liftH_le (H := RealGerm W.U), Cell.liftH_vol, Cell.liftH_vol]
  have R := k 0 live_zero
  refine le_trans ?_ (R.trans (vol_mono (Lat.merge_le.mpr ⟨s.arrow, ab⟩)))
  rw [← center.push]
  exact vol_mono (Lat.push_le.mpr (Lat.merge_le.mp le_rfl).1)

variable [HasInterchange]

lemma motif_shift {m : ι → ℕ} [∀ i, NeZero (m i)]
    (p : ComparableDims W.thermalScale (rack n) (rack m))
    {M : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℂ}
    {r : ℝ} (f : Fare W M r) (x : Presentation.Cell W X) :
    Sends (motif n x) (shift (motif m x) r) (fun i => M i ⊗ₖ 1) :=
  sends_repeat (A := modes W n) (D := modes W m) p f x

variable (n)

lemma Live.twist_sends (h : Live z) (x : Presentation.Cell W X) :
    Sends (motif n x) (motif n x) (fun i => twist (n i) (z i) ⊗ₖ 1) := by
  simpa using motif_shift (.refl _) (h.twist_fare n W) x

variable {n}

/-! ### Upper control on wrap -/

variable {F : Presentation.Cell W X} {L : ℝ}

lemma core_sends (h : Box S F L) (hc : Cheap W.toPace (rack n)) (hz : Live z) :
    Sends (motif n S.x) (shift (motif n F) (2*L)) (fun i => core (S.mat i) (n i) (z i)) := by
  refine max_sends (fun _ => one_pos) (fun i => core_hol _ (S.diff_entry i)) ?_ hz
  intro w hw
  change Rim w at hw
  have a := (feed_pushes n S hw.live).sends.post (h.feed hc hw.live).1
  have b := (hw.live.twist_sends n S.x).trans a
  exact (b.trans ((hw.inv.live.twist_sends n F).shift _)).congr
    (fun i => (core_eq _ _ (hw.ne i)).symm)

lemma spill_sends (h : Box S F L) (hc : Cheap W.toPace (rack n)) (hz : Live z) :
    Sends (motif n S.x) (shift (motif n F) (2*L)) (fun i => spill (S.mat i) (n i) (z i)) := by
  refine max_sends (fun _ => one_pos) (fun i => spill_hol _ (S.diff_entry i)) ?_ hz
  intro w hw
  have a := (core_sends h hc (Rim.live hw)).sub (core_sends h hc live_zero)
  have b : Toll W (fun i => ‖(w i ^ n i)⁻¹‖) 0 := by
    simp only [norm_inv, norm_pow, hw, one_pow, inv_one]
    exact Toll.const 1
  exact (a.smul_zero b).congr fun i => by
    rw [Pi.zero_apply, core_zero, core, add_sub_cancel_left,
      inv_smul_smul₀ (pow_ne_zero _ (Rim.ne hw i))]

/-! ### Landing the triangle -/

/-- Triangular part at 1 sends into this cell. -/
def Lands (S : Pad W X) (y : Presentation.Cell W ((GateSystem.pair (modes W n) X))) : Prop :=
  Sends (motif n S.x) y (fun i => triangle (S.mat i) (n i) 1)

namespace Lands

variable {y y' : Presentation.Cell W ((GateSystem.pair (modes W n) X))}

omit [HasInterchange] in
lemma inf (h : Lands S y) (k : Lands S y') : Lands S (y ⊓ y') :=
  sends_inf.mpr ⟨h,k⟩

omit [HasInterchange] in
lemma boundary (h : Lands S y) (hz : Rim z)
    {a : Presentation.Cell W X} {r : ℝ} (low : shift (motif n a) r ≤ y) :
    ∃ b, Sends (motif n S.x) b (fun i => triangle (S.mat i) (n i) (z i)) ∧
      shift (motif n a) r ≤ b ∧ vol b ≤ vol y := by
  let d := MatrixIso.unitary (modes W n) _ (fun i => twist_unitary (hz i) (n i))
  have hd (A : ThermalReg W.thermalScale) (x : Presentation.Cell W A) :
      run ((GateSystem.par d idG)) (motif n x) = motif n x := by
    rw [motif, run_par, run_id, ← Cell.base_eq]
    unfold d
    rw [MatrixIso.run_unitary_base]
  refine ⟨run ((GateSystem.par d idG)) y, ?_, ?_, (LatticeAction.vol_run ..).le⟩
  · have p := Cell.pushes_run ((GateSystem.par d idG)) (motif n S.x)
    rw [hd] at p
    apply p.out
    exact (Sends.trans h (Cell.pushes_run ((GateSystem.par d idG)) y).sends).congr
      fun i => (triangle_twist (S.mat i) (z i)).symm
  · have e := (LatticeAction.le_run ((GateSystem.par d idG)) ..).mpr low
    rwa [LatticeAction.run_shift, hd] at e

lemma volume (h : Lands S y) {a : Presentation.Cell W X} {r : ℝ} (low : shift (motif n a) r ≤ y) :
    vol (motif n (S 0)) ≤ vol y := by
  refine vol_max_floor (fun i => triangle_hol (S.mat i)) ?_ _
    (fun _ hz => h.boundary hz low)
  simp_rw [triangle_zero]
  exact (S.pushes 0 live_zero).pack_right _

end Lands

lemma lands_of_twist {y b : Presentation.Cell W ((GateSystem.pair (modes W n) X))}
    (hz : Live z) (hne : ∀ i, z i ≠ 0)
    (h : Sends (motif n S.x) b (fun i => triangle (S.mat i) (n i) (z i)))
    (k : Sends b y (fun i => twist (n i) (z i)⁻¹ ⊗ₖ 1)) :
    Lands S y :=
  (((hz.twist_sends n S.x).trans h).trans k).congr fun i => by
    rw [triangle_twist, ← Matrix.mul_assoc, ← mul_kronecker_mul, twist_mul,
      inv_mul_cancel₀ (hne i), twist_one, Matrix.mul_one, one_kronecker_one, Matrix.one_mul]

/-! ### Discarding wrap on good windows -/

variable {P : ℕ} [NeZero P] {m : ι → ℕ} [∀ i, NeZero (m i)]
variable {p : Fin P} {u v ε : ℝ}

omit [HasInterchange] in
lemma curl_guard (wk : WidthOK W.thermalScale P m u v L ε) (gp : Good L ε p)
    (peak : Peak (length P m) S t z) (ut : u ≤ t) :
    Fare W (fun i => curl ((length P m) i) (z i) * into p (m i)) (-(4*L)) := by
  apply Fare.of_bound
  filter_upwards [wk.guard gp ut] with i hi
  apply (norm_curl_into p _ (peak.norm i) peak.pos.le).trans
  exact Real.exp_le_exp.mpr ((le_div_iff₀' (W.thermalScale.temp_pos i)).mpr
    (by rw [mul_neg]; exact neg_le_neg hi))

/-- On a good window, the uncertain tail is negligible: the triangle
really sends into the window innovation. -/
lemma scan_triangle (wk : WidthOK W.thermalScale P m u v L ε) (gp : Good L ε p)
    (h : Box S F L) (hc : Cheap W.toPace (rack (length P m))) (peak : Peak (length P m) S t z) (ut : u ≤ t) :
    Sends (motif m S.x) (scan p (feed (length P m) S z)) (fun i => triangle (S.mat i) (m i) (z i)) := by
  have peer : ComparableDims W.thermalScale (rack m) (rack (length P m)) := (belt_peer ..).symm
  have little := motif_shift peer (curl_guard wk gp peak ut) S.x
  have tail := (spill_sends h hc peak.live).shift (-(4*L))
  rw [shift_shift, show 2*L + -(4*L) = -(2*L) by ring] at tail
  have error := ((little.trans tail).trans ((peak.live.twist_sends (length P m) F).shift _)).post
    (h.feed hc peak.live).lower
  have inc := motif_shift peer (.of_bdd (.of_forall fun i => norm_into p (m i))) S.x
  rw [shift_zero] at inc
  have main := inc.trans (feed_pushes (length P m) S peak.live).sends
  have k := (main.sub error).congr fun i => (triangle_into_eq ..).symm
  exact (scan_sends p _ k (fun _ => triangle_into_prior _ _ _ _)).congr fun _ => triangle_into ..

/-! ### Two-radius estimate -/

variable (wk : WidthOK W.thermalScale P m u v L ε)
include wk

omit [HasInterchange] in
lemma float_twist (peak : Peak (length P m) S t z) (tv : t ≤ v) :
    BoundedSurj W (rack m) (rack m) (fun i => twist (m i) (z i)⁻¹) (ε^2/L) := by
  have e i : twist (m i) (z i)⁻¹ * twist (m i) (z i) = 1 := by
    rw [twist_mul, inv_mul_cancel₀ (peak.ne_zero i), twist_one]
  refine (boundedSurj_iff e).mpr ⟨Fare.of_bound ?_, (peak.live.twist_fare m W).mono wk.fee_pos.le⟩
  filter_upwards [wk.short] with i hi
  apply (norm_twist_le_exp (by rw [norm_inv, peak.norm, radius, Real.exp_neg, inv_inv])
    peak.pos.le).trans
  refine Real.exp_le_exp.mpr ((le_div_iff₀' (W.thermalScale.temp_pos i)).mpr ?_)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left tv
    (mul_nonneg (W.thermalScale.temp_pos i).le (Nat.cast_nonneg _))).trans hi

/-- For a peak in our radii range with low excess volume, the window
adjustment gives a metric spoke; moreover the triangular part lands
inside each adjusted good innovation. -/
lemma make_spoke (h : Box S F L) (hc : Cheap W.toPace (rack (length P m))) (peak : Peak (length P m) S t z)
    (ut : u ≤ t) (tv : t ≤ v)
    (budget : vol (feed (length P m) S z) ≤ vol (S 0) + ε^2/L) :
    ∃ I : Fin P → Presentation.Cell W ((GateSystem.pair (modes W m) X)),
      Spoke (fun p => scan (m := m) (X := X) p) L ε (motif m (S 0)) (feed (length P m) S z) I ∧
      ∀ p, Good L ε p → Lands S (I p) := by
  have f := float_twist wk peak tv
  have a := (BoundedSurj.pushes (Y := modes W m) f (cellO W (modes W m))).pack_left (S 0)
  have d (p : Fin P) :=
    BoundedSurj.exists_push (Y := (GateSystem.pair (modes W m) X)) (f.kron_one X) (scan p (feed (length P m) S z))
  choose I g using d
  refine ⟨I, Spoke.of_calls scan_flag wk ?_ (fun _ => scan_repeat ..)
    (h.feed_center hc peak.live) ?_
    (fun p => ⟨call_square (g p) a, call_square a (g p)⟩), fun p gp => ?_⟩
  · rwa [vol_motif]
  · exact (LatticeAction.strip_pack_right ..).mpr f.strip_origin
  · exact lands_of_twist peak.live peak.ne_zero (scan_triangle wk gp h hc peak ut)
      (g p).sends

/-- Center recovery estimate. -/
theorem recovery_estimate [Stabilize.{1,1}] [HasSystem] [AtHeat W]
    {G : ℂ → Stable (Presentation.Cell W) X} {T : ModeSeries W X} {B a : ℝ}
    (tuned : T.Tuned (length P m) ε B a)
    (tracks : Tracks G T u v L ε)
    (hp : p.val = P/2) :
    dist ((Wiring.pack (Stable.pure (cellO W (modes W m))) (G 0)))
      (Stable.pure (scan p (T.nil (length P m)))) ≤ 1000*ε := by
  have hc : Cheap W.toPace (rack (length P m)) := wk.mild_belt (AtHeat.temp_eq (W := W))
  have hn := wk.length_tendsto
  obtain ⟨A,b,R,D,box,lines⟩ := tracks.obtain_pad wk.one_L wk.pos
  obtain ⟨z₁,k₁⟩ := obtain_peak R wk.u_pos hc hn
  obtain ⟨z₂,k₂⟩ := obtain_peak R wk.v_pos hc hn
  obtain ⟨outer,v₁⟩ := lines.outer tracks hc hn k₁ (tuned.grid b)
  obtain ⟨inner,v₂⟩ := lines.inner tracks hc hn k₂
  obtain ⟨I,s,i⟩ := make_spoke wk box hc k₁ le_rfl wk.uv v₁
  obtain ⟨J,t,j⟩ := make_spoke wk box hc k₂ wk.uv le_rfl v₂
  have pair (q) (gq : Good L ε q) :=
    ((i q gq).inf (j q gq)).volume (le_inf (s.strip q).lower (t.strip q).lower)
  have middle : dist (scan p (adjoin (T.nil (length P m)) b)) (motif m (R 0)) ≤ 64*ε := by
    apply s.recover t scan_flag wk pair (fun _ => scan_repeat ..) inner
      (tuned.monotone_adjoin b) _ hp
    apply (dist_triangle _ (adjoin (T.cyclic (length P m)) b) _).trans
    rw [dist_adjoin]
    exact (add_le_add outer (tuned.error wk.pos wk.small hn)).trans (by linarith only [wk.pos])
  apply (lines.export_dist _).trans
  rw [← scan_adjoin]
  exact (add_le_add le_rfl middle).trans (by linarith only [wk.pos])

end

universe v

theorem Recovery.of_estimates : HasInterchange → Recovery.{v} := by
  intro k
  exact ⟨fun wk tuned tracks _ hp => recovery_estimate wk tuned tracks hp⟩

end OAI.NumberTheory.Transcendence.Schanuel.Winding

end
end
