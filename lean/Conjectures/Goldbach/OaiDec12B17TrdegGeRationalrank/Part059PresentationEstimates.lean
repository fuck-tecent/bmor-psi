import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Projections
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part034VolumeLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part041LatticeMaps
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part048SumTransfer
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part080Interchange
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part009FinitePlace
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part034ColumnCosts
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part045TwoPlaceSampling
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part047LatticeOperations

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry.ArithmeticPresentations
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry

open OAI.NumberTheory.Transcendence.Schanuel Presentation Sampling Matrix Classical

structure ArithmeticPresentation (J X : Type) where
  K : Type
  [fintype : Fintype K]
  rows : Row J (K ⊕ X)

instance fieldbpd130p0 : OAI.projectionType (@ArithmeticPresentation.fintype) := @ArithmeticPresentation.fintype

/-! ## Shear-reflection for meets -/

def shear (X : Type) [DecidableEq X] (R : Type) [Ring R] : Matrix (X ⊕ X) (X ⊕ X) R :=
  fromBlocks (-1) 1 0 1

section
variable (X : Type) [DecidableEq X] [Fintype X]

lemma shear_twice (R : Type) [Ring R] :
    shear X R * shear X R = 1 := by
  simp [shear, fromBlocks_multiply]

lemma shear_onto (R : Type) [Ring R] : Onto (shear X R) :=
  Onto.of_inverse _ (shear_twice X R)

lemma shear_surj : Surj (shear X ℂ) :=
  shear_onto X ℂ

variable {J : Type} [Fintype J]

omit [Fintype X] in
lemma shear_run (σ : ℂ →+* ℂ) (z : J → ℂˣ) :
    Laurent.run σ z (shear X (Laurent J)) = shear X ℂ := by
  ext (i|i) (j|j) <;> simp [shear, Laurent.run_apply, Matrix.one_apply]

lemma shear_heightBound (u : HeightScope) : HasHeightBound u 3 (shear X (Laurent J)) := by
  rw [show shear X (Laurent J) = fromRows (fromCols (-1) 1) (fromCols 0 1) from by
    ext (i|i) (j|j) <;> rfl]
  exact ((HasHeightBound.one.neg.cols HasHeightBound.one).rows (HasHeightBound.zero.cols HasHeightBound.one)).mono (by norm_num)

end

/-! ## ArithmeticPresentation operations -/

variable {J X Y : Type}

namespace ArithmeticPresentation

abbrev leaf (r : Row J X) : ArithmeticPresentation J X where
  K := Empty
  rows := r.rows _ (Equiv.emptySum _ _).injective

abbrev reindex (t : ArithmeticPresentation J X) (e : X ≃ Y) : ArithmeticPresentation J Y where
  K := t.K
  rows := t.rows.rows _ ((Equiv.refl _).sumCongr e.symm).injective

variable {R : Bool → Type}

abbrev sigma (ts : ∀ i, ArithmeticPresentation J (R i)) : ArithmeticPresentation J (Sigma R) where
  K := Σ i, (ts i).K
  rows := (Row.sigma (fun i => (ts i).rows)).rows _ (Equiv.sigmaSumDistrib _ _).symm.injective

abbrev sides (t : ArithmeticPresentation J X) (s : ArithmeticPresentation J Y) (i : Bool) : ArithmeticPresentation J (bif i then Y else X) :=
  Bool.rec (motive := fun i => ArithmeticPresentation J (bif i then Y else X)) t s i

abbrev sum (t : ArithmeticPresentation J X) (s : ArithmeticPresentation J Y) : ArithmeticPresentation J (X ⊕ Y) :=
  (sigma (sides t s)).reindex (Equiv.sumEquivSigmaBool X Y).symm

variable [Fintype X] [Fintype Y]

abbrev fiber (t : ArithmeticPresentation J (X ⊕ Y)) : ArithmeticPresentation J Y where
  K := t.K ⊕ X
  rows := t.rows.rows _ (Equiv.sumAssoc ..).injective

abbrev push (t : ArithmeticPresentation J X) (M : Matrix Y X (Laurent J)) (h : Onto M) : ArithmeticPresentation J Y where
  K := t.K
  rows := t.rows.push (fromBlocks 1 0 0 M) (Onto.one.blocks h)

lemma onto_cols [DecidableEq Y] (M : Matrix Y X (Laurent J)) :
    Onto (fromCols M (1 : Matrix Y Y (Laurent J))) := fun y =>
  ⟨Sum.elim 0 y, by rw [fromCols_mulVec_sumElim, mulVec_zero, one_mulVec, zero_add]⟩

abbrev merge [DecidableEq Y] (t : ArithmeticPresentation J X) (s : ArithmeticPresentation J Y) (M : Matrix Y X (Laurent J)) :
    ArithmeticPresentation J Y :=
  (t.sum s).push (fromCols M 1) (onto_cols M)

abbrev meet [DecidableEq X] (t s : ArithmeticPresentation J X) : ArithmeticPresentation J X :=
  ((t.sum s).push _ (shear_onto X _)).fiber

/-! ## Evaluation -/

variable [Fintype J]

abbrev eval (t : ArithmeticPresentation J X) (σ : ℂ →+* ℂ) (z : J → ℂˣ) : PP X where
  K := t.K
  gen := t.rows.eval σ z

section
variable (σ : ℂ →+* ℂ) (z : J → ℂˣ)

lemma eval_leaf (r : Row J X) :
    (leaf r).eval σ z = (r.eval σ z).pp := rfl

lemma eval_reindex (t : ArithmeticPresentation J X) (e : X ≃ Y) :
    (t.reindex e).eval σ z = (t.eval σ z).reindex e := rfl

lemma eval_sigma [∀ i, Fintype (R i)] (ts : ∀ i, ArithmeticPresentation J (R i)) :
    (sigma ts).eval σ z = PP.sigma (fun i => (ts i).eval σ z) := by
  simp only [sigma, eval, Row.eval_rows, Row.eval_sigma]


lemma eval_sum (t : ArithmeticPresentation J X) (s : ArithmeticPresentation J Y) :
    (t.sum s).eval σ z = (t.eval σ z).sum (s.eval σ z) := by
  let : ∀ i : Bool, Fintype (bif i then Y else X)
    | false => inferInstanceAs (Fintype X)
    | true => inferInstanceAs (Fintype Y)
  rw [sum, eval_reindex, eval_sigma,
    show (fun i => (sides t s i).eval σ z) = PP.sides (t.eval σ z) (s.eval σ z) from by
      funext i; cases i <;> rfl]


lemma eval_fiber (t : ArithmeticPresentation J (X ⊕ Y)) :
    t.fiber.eval σ z = (t.eval σ z).fiber := rfl

lemma eval_push (t : ArithmeticPresentation J X) (M : Matrix Y X (Laurent J)) (h : Onto M) :
    (t.push M h).eval σ z = (t.eval σ z).push (Laurent.run σ z M) (h.run σ z) := by
  have r : Laurent.run σ z (fromBlocks (1 : Matrix t.K t.K (Laurent J)) 0 0 M) =
      fromBlocks 1 0 0 (Laurent.run σ z M) := by
    ext (i|i) (j|j) <;> simp [Laurent.run_apply, Matrix.one_apply]
  simp only [eval, PP.push, push, Row.eval_push, r]

lemma eval_merge [DecidableEq Y] (t : ArithmeticPresentation J X) (s : ArithmeticPresentation J Y) (M : Matrix Y X (Laurent J)) :
    (t.merge s M).eval σ z = (t.eval σ z).merge (s.eval σ z) (Laurent.run σ z M) := by
  have r : Laurent.run σ z (fromCols M (1 : Matrix Y Y (Laurent J))) =
      fromCols (Laurent.run σ z M) 1 := by
    ext i (j|j) <;> simp [Laurent.run_apply, Matrix.one_apply]
  simp only [merge, PP.merge, eval_push, eval_sum, r]

lemma eval_meet [DecidableEq X] (t s : ArithmeticPresentation J X) :
    (t.meet s).eval σ z =
      (((t.eval σ z).sum (s.eval σ z)).push _ (shear_surj X)).fiber := by
  simp only [meet, eval_fiber, eval_push, eval_sum, shear_run]

end

/-! ## Budgets -/

/-- ArithmeticPresentation validity, including site count cap N. -/
structure OK (t : ArithmeticPresentation J X) (μ : Places.Law) (N : ℕ) (d e c : ℝ) : Prop where
  valid : t.rows.Valid μ d e c
  sites : t.rows.portLayout.sites.card ≤ N

variable {μ : Places.Law} {N : ℕ} {d e c : ℝ}

lemma ok_leaf {r : Row J X} (hr : r.Valid μ d e c) (hn : r.portLayout.sites.card ≤ N) :
    (leaf r).OK μ N d e c :=
  ⟨hr.rows _ (Equiv.injective _), hn⟩

lemma push_heightBound {u : HeightScope} {t : ArithmeticPresentation J X} (h : HasHeightBound u c t.rows.mat)
    {M : Matrix Y X (Laurent J)} (hM : Onto M) {b} (hm : HasHeightBound u b M) :
    HasHeightBound u ((1+b)+c) (t.push M hM).rows.mat := by
  unfold push Row.push
  simpa only [zero_add] using (HasHeightBound.one.blocks hm).mul h

namespace OK

variable {t : ArithmeticPresentation J X}

lemma mono (h : t.OK μ N d e c) {N' d' e' c'} (hn : N ≤ N') (hd : d ≤ d') (he : e ≤ e')
    (hc : c ≤ c') : t.OK μ N' d' e' c' :=
  ⟨h.valid.mono hd he hc, h.sites.trans hn⟩

lemma reindex (h : t.OK μ N d e c) (f : X ≃ Y) : (t.reindex f).OK μ N d e c :=
  ⟨h.valid.rows _ (Equiv.injective _), h.sites⟩

lemma fiber {t : ArithmeticPresentation J (X ⊕ Y)} (h : t.OK μ N d e c) : t.fiber.OK μ N d e c :=
  ⟨h.valid.rows _ (Equiv.injective _), h.sites⟩

lemma push (h : t.OK μ N d e c) {M : Matrix Y X (Laurent J)} (hM : Onto M)
    {b} (hm : HasHeightBound (.all μ) b M) :
    (t.push M hM).OK μ N d e ((1+b)+c) := by
  refine ⟨?_, h.sites⟩
  simpa only [ArithmeticPresentation.push,zero_add] using
    h.valid.push _ (Onto.one.blocks hM) (HasHeightBound.one.blocks hm)

lemma sigma [∀ i, Fintype (R i)] (ts : ∀ i, ArithmeticPresentation J (R i))
    (h : ∀ i, (ts i).OK μ N d e c) :
    (sigma ts).OK μ (2*N) (Row.overhead N*d) (5*e) (1+(c+c)) :=
  ⟨(Row.valid_sigma (fun i => (ts i).rows) (fun i => (h i).valid)
    (fun i => (h i).sites)).rows _ (Equiv.injective _),
    Row.sites_sigma _ (fun i => (h i).sites)⟩

lemma sum {s : ArithmeticPresentation J Y} (h : t.OK μ N d e c) (k : s.OK μ N d e c) :
    (t.sum s).OK μ (2*N) (Row.overhead N*d) (5*e) (1+(c+c)) := by
  let : ∀ i : Bool, Fintype (bif i then Y else X)
    | false => inferInstanceAs (Fintype X)
    | true => inferInstanceAs (Fintype Y)
  exact (sigma (sides t s) (by rintro (_|_); exact h; exact k)).reindex _

end OK

end ArithmeticPresentation
end OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry

end
end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry.PresentationEstimates
section

/-!
# Archimedean and local lattice estimates

A shear and restriction realize the lattice meet. Scaling by scalars of
suitable size realizes translation. Pushes preserve strips and calls under
the stated bounds. Finally, a directed gap is the real germ of a difference
of normalized generator totals, allowing a sufficiently close substitute
matrix in the push.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry

open OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice ThermalPrice Matrix OAI.Analysis Filter Topology

variable {ι : Type}

/-- Insertion equation for the shear. -/
lemma shear_inr (X : Type) [Fintype X] [DecidableEq X] :
    shear X ℂ * fromRows (0 : Matrix X X ℂ) 1 = fromRows 1 1 := by
  simp [shear, fromBlocks_mul_fromRows]

lemma shear_inj (X : Type) [Fintype X] [DecidableEq X] : Inj (shear X ℂ) := by
  have h : Function.Involutive (shear X ℂ).mulVec := by
    intro v; rw [mulVec_mulVec, shear_twice, one_mulVec]
  exact h.injective

variable {R : Reg ι}

namespace PhA

variable [Sound] {W : Env ι} {x y : Floor W R} {s t : ℝ}
variable {M N : Mats R.toFrame R}
open Lat

lemma arrow_origin
    (h : ∀ᶠ i in W.U, MatrixHeight.LocalBound (.arch 1) (s / W.t i) (M i)) :
    (origin W R).Arrow (shift (origin W R) s) M := by
  suffices hm : Fare W.thermalScale M s by
    simpa only [Lat.rescale_self] using Floor.arrow_origin R R (Pace.fits_of_eq rfl) hm
  intro r hr
  filter_upwards [h] with i hi
  exact le_trans hi.arch
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hr.le (W.t_pos i).le))

lemma meet (p q : Rep W R.bulk R) :
    ((p.sum q).push (R.toFrame.sum R) _ (fun i => shear_surj (R i))).fiber.lat = p.lat ⊓ q.lat := by
  rw [Rep.fiber_lat, Rep.push_lat, Rep.sum_lat,
    push_eq_pull _ _ _ (fun i => shear (R i) ℂ) _ (fun _ => shear_inj _)
      (fun _ => shear_twice _ _) (fun _ => shear_twice _ _)]
  apply eq_of_forall_le_iff
  intro z
  rw [le_pull, arrow_pull]
  simp only [shear_inr, arrow_rows, le_inf_iff]
  rfl

private lemma scalarArrow (x : Floor W R) (c : ι → ℂˣ)
    (hc : Tendsto (fun i => W.t i * Real.log ‖(c i : ℂ)‖) W.U (𝓝 s)) :
    x.Arrow (shift x s) (fun i => (c i : ℂ) • 1) := by
  apply Lat.Arrow.of_shift
  intro r hr
  rw [shift_shift]
  apply x.arrow_one.smul
  filter_upwards [hc.eventually (ge_mem_nhds (lt_add_of_pos_right s hr))] with i hi
  refine ⟨_, ?_, rfl⟩
  rw [← Real.log_le_iff_le_exp (norm_pos_iff.mpr (c i).ne_zero), le_div_iff₀' (W.t_pos i)]
  exact hi

lemma scalar (x : Floor W R) (c : ι → ℂˣ)
    (hc : Tendsto (fun i => W.t i * Real.log ‖(c i : ℂ)‖) W.U (𝓝 s))
    (eq : ∀ i, M i = (c i : ℂ) • 1)
    (hm : ∀ i, Surj (M i)) :
    x.push R M hm = shift x s := by
  obtain rfl : M = _ := funext eq
  apply push_eq_of_inverse (N := fun i => ((c i)⁻¹ : ℂˣ).val • 1)
    (fun i => by simp [smul_smul]) (scalarArrow x c hc)
  rw [shift_arrow]
  apply scalarArrow x (fun i => (c i)⁻¹)
  simpa only [Units.val_inv_eq_inv_val, norm_inv, Real.log_inv, mul_neg] using hc.neg

lemma calls (x y : Floor W R) (hm : ∀ i, Surj (M i)) (s : ℝ) :
    call (x.push R M hm) (y.push R M hm) s = call x y s := by
  rw [call, gap, ← push_shift, ← push_sup, Lat.vol_gl, Lat.vol_gl, add_sub_add_right_eq_sub]
  rfl

lemma strip (hm : ∀ i, Surj (M i)) (inv : ∀ i, M i * N i = 1)
    (h : ∀ᶠ i in W.U, MatrixHeight.LocalBound (.arch 1) (t / W.t i) (M i))
    (k : ∀ᶠ i in W.U, MatrixHeight.LocalBound (.arch 1) (t / W.t i) (N i))
    (hx : Strip x (origin W R) s) :
    Strip (x.push R M hm) (origin W R) (s + t) := by
  have l : Strip (x.push R M hm) ((origin W R).push R M hm) s := by
    rwa [strip_iff, calls, calls, ← strip_iff]
  apply l.trans
  refine ⟨push_le.mpr (arrow_origin h),?_⟩
  rw [← push_shift]
  simpa only [inv] using!
    ((shift (origin W R) t).arrow_push R M hm).comp (arrow_origin k)

lemma merge_zero (x y : Floor W R) : x.merge y 0 = y :=
  le_antisymm (merge_le.mpr ⟨x.arrow_zero y, le_rfl⟩) (merge_le.mp le_rfl).2

lemma merge_close
    (hx : Strip x (origin W R) s) (hy : Strip y (origin W R) t)
    (h : ∀ᶠ i in W.U, MatrixHeight.LocalBound (.arch 1) ((-t - s) / W.t i) ((N - M) i)) :
    x.merge y N = x.merge y M := by
  have hd : x.Arrow y (N - M) := by
    have a := (arrow_origin h).shift s
    rw [shift_shift, sub_add_cancel] at a
    exact (a.pre hx.1).post hy.lower
  apply eq_of_forall_ge_iff
  intro z
  rw [merge_le, merge_le]
  constructor
  · rintro ⟨e,k⟩
    exact ⟨by simpa only [← sub_eq_add_neg, sub_sub_cancel] using e.add (hd.neg.post k), k⟩
  · rintro ⟨e,k⟩
    exact ⟨by simpa only [sub_add_cancel] using (hd.post k).add e, k⟩

lemma gap_price (p q : Rep W R.bulk R) (hm : ∀ i, Surj (M i))
    (hx : Strip p.lat (origin W R) s) (hy : Strip q.lat (origin W R) t)
    (h : ∀ᶠ i in W.U, MatrixHeight.LocalBound (.arch 1) ((-t - s) / W.t i) ((N - M) i)) :
    gap (p.lat.push R M hm) q.lat = trim W.U (fun i =>
      ((p.pp i).merge (q.pp i) (N i)).gen.total (W.bell i) / R.bulk i -
        ((p.pp i).merge (q.pp i) 0).gen.total (W.bell i) / R.bulk i) := by
  have neg : (q.lat) = (p.merge q 0).lat := by rw [Rep.merge_lat, merge_zero]
  rw [gap, ← merge_eq_sup, ← merge_close hx hy h, ← Rep.merge_lat, neg,
    Rep.vol_lat, Rep.vol_lat, Rep.vol, Rep.vol, ← trim_sub]
  congr 1
  funext i
  change ((p.pp i).merge (q.pp i) (N i)).total _ / _ -
    ((p.pp i).merge (q.pp i) 0).total _ / _ = _
  rw [← sub_div, ← sub_div]
  simp only [PP.merge, PP.total, PP.push_cond, sub_sub_sub_cancel_right]

end PhA

namespace PhP

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
variable [HasFullValueGroup]
variable [ValuedLatticeLaws] {W : ValuedEnvironment ι} {x y : ValuedRegisterLattice W R} {s t : ℝ}
variable {M N : Mats R.toFrame R}
open ValuedLattice

lemma arrow_origin
    (h : ∀ᶠ i in W.U, MatrixHeight.LocalBound (.fin LocalWeights.valuationPlace) (s / W.t i) (M i)) :
    (originₚ W R).Arrow (shift (originₚ W R) s) M := by
  let c (i : ι) : ℂ := HasFullValueGroup.exp (s / W.t i)
  let B : Mats R.toFrame R := fun i => (c i)⁻¹ • M i
  have lit : (ValuedPresentation.origin W R).Lit (ValuedPresentation.origin W R) B := by
    refine ⟨fun _ => 0, by simpa using W.mild_const 0, ?_⟩
    filter_upwards [h] with i hi
    have hb : matrixMaxNorm (B i) ≤ 1 := by
      unfold B c
      rw [matrixMaxNorm_smul, map_inv₀, HasFullValueGroup.ν_exp, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
      exact (entrywiseNormBound_iff ..).mp ⟨(Real.exp_pos _).le,hi⟩
    exact ⟨B i, ValuedColumnCost.atom _ _ hb, PP.wire_action ..⟩
  apply lit.lat_arrow.smul
  exact .of_forall fun i => ⟨c i, (HasFullValueGroup.ν_exp _).le, (smul_inv_smul₀ (HasFullValueGroup.exp_ne_zero _) _).symm⟩

lemma meet (p q : ValuedPresentation W R.bulk R) :
    ((p.sum q).push (R.toFrame.sum R) _ (fun i => shear_surj (R i))).fiber.lat = p.lat ⊓ q.lat := by
  rw [ValuedPresentation.fiber_lat, ValuedPresentation.push_lat, ValuedPresentation.sum_lat,
    push_eq_pull _ _ _ (fun i => shear (R i) ℂ) _ (fun _ => shear_inj _)
      (fun _ => shear_twice _ _) (fun _ => shear_twice _ _)]
  apply eq_of_forall_le_iff
  intro z
  rw [le_pull, arrow_pull]
  simp only [shear_inr, arrow_rows, le_inf_iff]
  rfl

private lemma scalarArrow (x : ValuedRegisterLattice W R) (c : ι → ℂˣ)
    (hc : Tendsto (fun i => W.t i * Real.log (ν (c i : ℂ))) W.U (𝓝 s)) :
    x.Arrow (shift x s) (fun i => (c i : ℂ) • 1) := by
  apply ValuedLattice.Arrow.of_shift
  intro r hr
  rw [shift_shift]
  apply x.arrow_one.smul
  filter_upwards [hc.eventually (ge_mem_nhds (lt_add_of_pos_right s hr))] with i hi
  refine ⟨_, ?_, rfl⟩
  rw [← Real.log_le_iff_le_exp (ν.pos (c i).ne_zero), le_div_iff₀' (W.t_pos i)]
  exact hi

lemma scalar (x : ValuedRegisterLattice W R) (c : ι → ℂˣ)
    (hc : Tendsto (fun i => W.t i * Real.log (ν (c i : ℂ))) W.U (𝓝 s))
    (eq : ∀ i, M i = (c i : ℂ) • 1)
    (hm : ∀ i, Surj (M i)) :
    x.push R M hm = shift x s := by
  obtain rfl : M = _ := funext eq
  apply push_eq_of_inverse (N := fun i => ((c i)⁻¹ : ℂˣ).val • 1)
    (fun i => by simp [smul_smul]) (scalarArrow x c hc)
  rw [shift_arrow]
  apply scalarArrow x (fun i => (c i)⁻¹)
  simpa only [Units.val_inv_eq_inv_val, map_inv₀, Real.log_inv, mul_neg] using hc.neg

lemma calls (x y : ValuedRegisterLattice W R) (hm : ∀ i, Surj (M i)) (s : ℝ) :
    call (x.push R M hm) (y.push R M hm) s = call x y s := by
  rw [call, gap, ← push_shift, ← push_sup, ValuedLattice.vol_gl, ValuedLattice.vol_gl, add_sub_add_right_eq_sub]
  rfl

lemma strip (hm : ∀ i, Surj (M i)) (inv : ∀ i, M i * N i = 1)
    (h : ∀ᶠ i in W.U, MatrixHeight.LocalBound (.fin LocalWeights.valuationPlace) (t / W.t i) (M i))
    (k : ∀ᶠ i in W.U, MatrixHeight.LocalBound (.fin LocalWeights.valuationPlace) (t / W.t i) (N i))
    (hx : Strip x (originₚ W R) s) :
    Strip (x.push R M hm) (originₚ W R) (s + t) := by
  have l : Strip (x.push R M hm) ((originₚ W R).push R M hm) s := by
    rwa [strip_iff, calls, calls, ← strip_iff]
  apply l.trans
  refine ⟨push_le.mpr (arrow_origin h),?_⟩
  rw [← push_shift]
  simpa only [inv] using!
    ((shift (originₚ W R) t).arrow_push R M hm).comp (arrow_origin k)

lemma merge_zero (x y : ValuedRegisterLattice W R) : x.merge y 0 = y :=
  le_antisymm (merge_le.mpr ⟨x.arrow_zero y, le_rfl⟩) (merge_le.mp le_rfl).2

lemma merge_close
    (hx : Strip x (originₚ W R) s) (hy : Strip y (originₚ W R) t)
    (h : ∀ᶠ i in W.U, MatrixHeight.LocalBound (.fin LocalWeights.valuationPlace) ((-t - s) / W.t i) ((N - M) i)) :
    x.merge y N = x.merge y M := by
  have hd : x.Arrow y (N - M) := by
    have a := (arrow_origin h).shift s
    rw [shift_shift, sub_add_cancel] at a
    exact (a.pre hx.1).post hy.lower
  apply eq_of_forall_ge_iff
  intro z
  rw [merge_le, merge_le]
  constructor
  · rintro ⟨e,k⟩
    exact ⟨by simpa only [← sub_eq_add_neg, sub_sub_cancel] using e.add (hd.neg.post k), k⟩
  · rintro ⟨e,k⟩
    exact ⟨by simpa only [sub_add_cancel] using (hd.post k).add e, k⟩

lemma gap_price (p q : ValuedPresentation W R.bulk R) (hm : ∀ i, Surj (M i))
    (hx : Strip p.lat (originₚ W R) s) (hy : Strip q.lat (originₚ W R) t)
    (h : ∀ᶠ i in W.U, MatrixHeight.LocalBound (.fin LocalWeights.valuationPlace) ((-t - s) / W.t i) ((N - M) i)) :
    gap (p.lat.push R M hm) q.lat = trim W.U (fun i =>
      ((p.pp i).merge (q.pp i) (N i)).gen.totalₚ (W.bell i) / R.bulk i -
        ((p.pp i).merge (q.pp i) 0).gen.totalₚ (W.bell i) / R.bulk i) := by
  have neg : (q.lat) = (p.merge q 0).lat := by rw [ValuedPresentation.merge_lat, merge_zero]
  rw [gap, ← merge_eq_sup, ← merge_close hx hy h, ← ValuedPresentation.merge_lat, neg,
    ValuedPresentation.vol_lat, ValuedPresentation.vol_lat, ValuedPresentation.vol, ValuedPresentation.vol, ← trim_sub]
  congr 1
  funext i
  change ((p.pp i).merge (q.pp i) (N i)).totalₚ _ / _ -
    ((p.pp i).merge (q.pp i) 0).totalₚ _ / _ = _
  rw [← sub_div, ← sub_div]
  simp only [PP.merge, PP.totalₚ, PP.push_cond, sub_sub_sub_cancel_right]

end PhP

end OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry

end
end
