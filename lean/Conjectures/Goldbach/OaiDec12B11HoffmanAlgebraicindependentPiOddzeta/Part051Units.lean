import Mathlib.Analysis.Complex.Convex
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Maps.Proper.Basic
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part018Diagram
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part019Shuffle
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part020Fiber
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part030PullH
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part041Turn

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.Betti.Subdivision
section

/-!
# Barycentric subdivision on tuples; acyclicity of locally zero cochains

We want the standard subdivision argument on cochains to prove
that the subcomplex of locally zero cochains is acyclic. To this
end we use the barycentric subdivision operator on tuple cochains
of sets equipped with a barycenter operation. For tuples of rational
points of a simplex the operator is nilpotent on any cochain which
is zero on all sufficiently small tuples. Thus summing homotopies
gives a solution to `d b = c`, natural under restriction to subsimplices.
This lets us pass to test cochains, by pulling back
to each simplex.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Betti.Subdivision

variable {P Q A : Type} [AddCommGroup A] {m n : ℕ}

/-- Tuple cochains, indexed by tuple length rather than simplicial degree
(including the empty tuple). -/
abbrev Co (P A : Type) (n : ℕ) := (Fin n → P) → A

def d : Co P A n →+ Co P A (n+1) where
  toFun c v := altSum fun i => c (v ∘ i.succAbove)
  map_zero' := funext fun _ => altSum_zero
  map_add' _ _ := funext fun _ => altSum_add _ _

theorem d_apply (c : Co P A n) (v) :
    d c v = altSum (fun i => c (v ∘ i.succAbove)) := rfl

theorem d_d (c : Co P A n) : d (d c) = 0 := by
  funext v
  simp only [d_apply]
  apply altSum_altSum
  intro i j h
  refine congrArg c (funext fun k => congrArg v ?_)
  rw [← Fin.succAbove_succAbove_succAbove_predAbove,
    Fin.succAbove_castSucc_of_le _ _ h, Fin.predAbove_castSucc_of_le _ _ h]

def cone (x : P) : Co P A (n+1) →+ Co P A n where
  toFun c v := c (Fin.cons x v)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem cone_d (x : P) (c : Co P A (n+1)) :
    cone x (d c) = c - d (cone x c) := by
  funext v
  change d c (Fin.cons x v) = c v - altSum (fun i =>
    c (Fin.cons x (v ∘ i.succAbove)))
  rw [d_apply, altSum_succ]
  congr 1
  · refine congrArg altSum (funext fun i => congrArg c (funext fun j => ?_))
    cases j using Fin.cases <;> simp [Fin.succ_succAbove_succ]

theorem cone_d_zero (x : P) (c : Co P A 0) : cone x (d c) = c := by
  funext v
  change d c (Fin.cons x v) = _
  rw [d_apply, altSum_succ, altSum_nil, sub_zero]
  exact congrArg c (Subsingleton.elim _ _)

def pull (f : P → Q) : Co Q A n →+ Co P A n where
  toFun c v := c (f ∘ v)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem pull_apply (f : P → Q) (c : Co Q A n) (v) :
    pull f c v = c (f ∘ v) := rfl

theorem d_pull (f : P → Q) (c : Co Q A n) :
    d (pull f c) = pull f (d c) := rfl

theorem cone_pull (f : P → Q) (x : P) (c : Co Q A (n+1)) :
    cone x (pull f c) = pull f (cone (f x) c) :=
  funext fun _ => congrArg c (Fin.comp_cons ..)

abbrev Center (P : Type) := ∀ n : ℕ, (Fin (n+1) → P) → P

def Comm (b : Center P) (r : Center Q) (f : P → Q) : Prop :=
  ∀ n v, f (b n v) = r n (f ∘ v)

/-- Subdivision, defined by subdividing the boundary
and coning from the center. -/
def sd (b : Center P) : ∀ {n}, Co P A n →+ Co P A n
  | 0 => AddMonoidHom.id _
  | n+1 => {
    toFun c v := d (sd b (cone (b n v) c)) v
    map_zero' := by funext; simp
    map_add' := by intros; funext; simp }

theorem sd_apply (b : Center P) (c : Co P A (n+1)) (v) :
    sd b c v = d (sd b (cone (b n v) c)) v := by
  rw [sd]; rfl

theorem sd_zero (b : Center P) (c : Co P A 0) :
    sd b c = c := by rw [sd]; rfl

theorem sd_d (b : Center P) (c : Co P A n) :
    sd b (d c) = d (sd b c) := by
  induction n with
  | zero =>
    funext
    rw [sd_apply, cone_d_zero]
  | succ n ih =>
    funext
    rw [sd_apply, cone_d, map_sub, map_sub, ih, d_d, sub_zero]

variable {b : Center P} {r : Center Q} {f : P → Q}

theorem Comm.sd_pull (h : Comm b r f) (c : Co Q A n) :
    sd b (pull f c) = pull f (sd r c) := by
  induction n with
  | zero => rw [sd_zero, sd_zero]
  | succ n ih =>
    funext
    rw [sd_apply, cone_pull, ih, d_pull, pull_apply, pull_apply, h, sd_apply]

/-- Homotopy. Recursively let
`K = 1 - sd - d H` and define `H` at the next step by applying
`K` after coning. -/
def H (b : Center P) : ∀ {n}, Co P A (n+1) →+ Co P A n
  | 0 => 0
  | n+1 =>
    let k : Co P A (n+1) →+ Co P A (n+1) :=
      AddMonoidHom.id _ - sd b - d.comp (H b)
    { toFun := fun c v => k (cone (b n v) c) v
      map_zero' := by funext; simp
      map_add' := by intros; funext; simp }

def K (b : Center P) : Co P A (n+1) →+ Co P A (n+1) :=
  AddMonoidHom.id _ - sd b - d.comp (H b)

theorem K_apply (b : Center P) (c : Co P A (n+1)) :
    K b c = c - sd b c - d (H b c) := rfl

theorem H_zero (b : Center P) (c : Co P A 1) : H b c = 0 := by
  rw [H]; rfl

theorem H_apply (b : Center P) (c : Co P A (n+2)) (v) :
    H b c v = K b (cone (b n v) c) v := by rw [H]; rfl

private theorem H_d_aux (h : ∀ z : Co P A n, K b (d z) = 0)
    (c : Co P A (n+1)) :
    H b (d c) = K b c := by
  funext
  rw [H_apply, cone_d, map_sub, h, sub_zero]

theorem K_d (b : Center P) (c : Co P A n) :
    K b (d c) = 0 := by
  induction n with
  | zero => rw [K_apply, sd_d, sd_zero, H_zero, map_zero, sub_zero, sub_self]
  | succ n ih =>
    rw [K_apply, sd_d, H_d_aux ih, K_apply, map_sub, map_sub, d_d, sub_zero, sub_self]

theorem H_d (b : Center P) (c : Co P A (n+1)) :
    H b (d c) = c - sd b c - d (H b c) :=
  H_d_aux (K_d b) c

theorem d_H (b : Center P) (c : Co P A (n+1)) (hc : d c = 0) :
    d (H b c) = c - sd b c :=
  (sub_eq_zero.mp ((H_d b c).symm.trans (by rw [hc, map_zero]))).symm

theorem Comm.H_pull (h : Comm b r f) (c : Co Q A (n+1)) :
    H b (pull f c) = pull f (H r c) := by
  induction n with
  | zero => rw [H_zero, H_zero, map_zero]
  | succ n ih =>
    funext
    rw [pull_apply, H_apply, H_apply, cone_pull, K_apply, K_apply,
      h.sd_pull, ih, d_pull, h]
    rfl

/-! ### Natural primitive -/

def Nil (b : Center P) (c : Co P A n) : Prop := ∃ k : ℕ, (sd b)^[k] c = 0

def telescope (b : Center P) : ℕ → Co P A (n+1) → Co P A n
  | 0, _ => 0
  | k+1, c => H b c + telescope b k (sd b c)

theorem telescope_zero (b : Center P) (k : ℕ) :
    telescope (n := n) (A := A) b k 0 = 0 := by
  induction k <;> simp [telescope, *]

theorem d_telescope {k : ℕ} {c : Co P A (n+1)}
    (hc : d c = 0) (hk : (sd b)^[k] c = 0) :
    d (telescope b k c) = c := by
  induction k generalizing c with
  | zero =>
    rw [telescope, map_zero]
    exact hk.symm
  | succ k ih =>
    have hc' : d (sd b c) = 0 := by rw [← sd_d, hc, map_zero]
    rw [telescope, map_add, d_H _ _ hc, ih hc' hk, sub_add_cancel]

theorem telescope_eq {c : Co P A (n+1)} {k l : ℕ}
    (hk : (sd b)^[k] c = 0) (hl : (sd b)^[l] c = 0) :
    telescope b k c = telescope b l c := by
  induction k generalizing l c with
  | zero => rw [show c = 0 from hk, telescope_zero, telescope_zero]
  | succ k ih =>
    cases l with
    | zero => rw [show c = 0 from hl, telescope_zero, telescope_zero]
    | succ l => rw [telescope, telescope, ih (c := sd b c) (l := l) hk hl]

theorem Comm.sd_iterate_pull (h : Comm b r f) (k : ℕ) (c : Co Q A n) :
    (sd b)^[k] (pull f c) = pull f ((sd r)^[k] c) :=
  (Function.Semiconj.iterate_right (fun z => (h.sd_pull z).symm) k c).symm

theorem Comm.telescope_pull (h : Comm b r f) (k : ℕ) (c : Co Q A (n+1)) :
    telescope b k (pull f c) = pull f (telescope r k c) := by
  induction k generalizing c with
  | zero => simp [telescope]
  | succ k ih =>
    rw [telescope, h.H_pull, h.sd_pull, ih, ← map_add, telescope]

open Classical in
/-- For a cochain killed by some iterate of subdivision. -/
def primitive (b : Center P) (c : Co P A (n+1)) : Co P A n :=
  if h : Nil b c then telescope b h.choose c else 0

theorem primitive_eq {c : Co P A (n+1)} {k : ℕ} (hk : (sd b)^[k] c = 0) :
    primitive b c = telescope b k c := by
  have h : Nil b c := ⟨k, hk⟩
  rw [primitive, dite_eq_left h]
  exact telescope_eq h.choose_spec hk

theorem primitive_zero : primitive (n := n) (A := A) b 0 = 0 :=
  (primitive_eq (k := 0) rfl).trans (telescope_zero ..)

theorem d_primitive {c : Co P A (n+1)} (hc : d c = 0) (hn : Nil b c) :
    d (primitive b c) = c := by
  obtain ⟨_, hk⟩ := hn
  rw [primitive_eq hk, d_telescope hc hk]

theorem Comm.primitive_pull (h : Comm b r f) {c : Co Q A (n+1)} (hc : Nil r c) :
    primitive b (pull f c) = pull f (primitive r c) := by
  obtain ⟨k, hk⟩ := hc
  have hk' : (sd b)^[k] (pull f c) = 0 := by rw [h.sd_iterate_pull, hk, map_zero]
  rw [primitive_eq hk', primitive_eq hk, h.telescope_pull]

/-! ### Mesh -/

def shrink (N : ℕ) : ℝ := N / (N + 1 : ℝ)

theorem shrink_nonneg (N) : 0 ≤ shrink N := by unfold shrink; positivity

theorem shrink_lt_one (N) : shrink N < 1 :=
  (div_lt_one (by positivity : 0 < (N + 1 : ℝ))).mpr (lt_add_one _)

theorem shrink_mono : Monotone shrink := by
  intro i j h
  have : (i : ℝ) ≤ j := by exact_mod_cast h
  unfold shrink
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

section

variable [PseudoMetricSpace P]

def Mesh (v : Fin n → P) (D : ℝ) : Prop :=
  ∀ i j, dist (v i) (v j) ≤ D

/-- Fits inside any closed ball containing the tuple. -/
def Inside (v : Fin n → P) (x : P) : Prop :=
  ∀ p R, (∀ i, dist (v i) p ≤ R) → dist x p ≤ R

structure Contracts (b : Center P) : Prop where
  inside (n v) : Inside v (b n v)
  dist_le (n v) {D} : Mesh v D → ∀ i, dist (v i) (b n v) ≤ shrink n * D

theorem Contracts.sd_zero (hb : Contracts b) {v : Fin n → P}
    {D : ℝ} (hD : 0 ≤ D) (hv : Mesh v D) {N : ℕ} (hn : n ≤ N + 1) (c : Co P A n)
    (hc : ∀ w, Mesh w (shrink N * D) → (∀ j, Inside v (w j)) → c w = 0) :
    sd b c v = 0 := by
  induction n with
  | zero =>
    rw [Subdivision.sd_zero]
    exact hc v (fun i => i.elim0) (fun i => i.elim0)
  | succ n ih =>
    rw [sd_apply, d_apply]
    refine Eq.trans (congrArg altSum (funext fun i => ?_)) (altSum_zero (n := n+1))
    refine ih (fun _ _ => hv _ _) (by omega) _ (fun w hw hi => ?_)
    have hin (j) : Inside v (w j) :=
      fun p R h => hi j p R (fun _ => h _)
    have hdist (j) : dist (w j) (b n v) ≤ shrink N * D :=
      (hin j _ _ (hb.dist_le n v hv)).trans
        (mul_le_mul_of_nonneg_right (shrink_mono (by omega)) hD)
    refine hc (Fin.cons (b n v) w) ?_ ?_
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [Fin.cons_zero, Fin.cons_succ]
      · rw [dist_self]; exact mul_nonneg (shrink_nonneg _) hD
      · rw [dist_comm]; exact hdist _
      · exact hdist _
      · exact hw _ _
    · intro j
      cases j using Fin.cases
      · exact hb.inside n v
      · rw [Fin.cons_succ]; exact hin _

theorem Contracts.sd_iterate_zero (hb : Contracts b) {ε : ℝ}
    {c : Co P A n} (hc : ∀ v, Mesh v ε → c v = 0)
    (k : ℕ) {D : ℝ} (hD : 0 ≤ D) (hk : shrink n ^ k * D ≤ ε)
    (v) (hv : Mesh v D) :
    (sd b)^[k] c v = 0 := by
  induction k generalizing D v with
  | zero =>
    rw [pow_zero, one_mul] at hk
    exact hc v fun i j => (hv i j).trans hk
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rw [pow_succ, mul_assoc] at hk
    exact hb.sd_zero hD hv (Nat.le_succ n) _ fun w hw _ =>
      ih (mul_nonneg (shrink_nonneg _) hD) hk w hw

open Filter in
theorem Contracts.nil [BoundedSpace P] (hb : Contracts b)
    {ε : ℝ} (hε : 0 < ε) {c : Co P A n} (hc : ∀ v, Mesh v ε → c v = 0) :
    Nil b c := by
  have hp : Bornology.IsBounded (Set.univ : Set P) :=
    Bornology.isBounded_univ.mpr inferInstance
  obtain ⟨D, hd, hD⟩ := ((eventually_gt_atTop 0).and
    (Metric.isBounded_iff_eventually.mp hp)).exists
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε hd) (shrink_lt_one n)
  exact ⟨k, funext fun v => hb.sd_iterate_zero hc k hd.le ((lt_div_iff₀ hd).mp hk).le v
    (fun _ _ => hD trivial trivial)⟩

end

/-! ### Rational points of simplices -/

theorem blend_dist_le_sum (v : Fin (n+1) → simplex m) (x : simplex n) (p) :
    dist (blend v x) p ≤ ∑ i, x.val i * dist (v i) p := by
  change dist (blend v x).val p.val ≤ _
  refine (dist_pi_le_iff (Finset.sum_nonneg fun i _ =>
    mul_nonneg (x.property.1 i) dist_nonneg)).mpr fun j => ?_
  have e : (blend v x).val j - p.val j =
      ∑ i, x.val i * ((v i).val j - p.val j) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, x.property.2, one_mul,
      blend_coord]
  rw [Real.dist_eq, e]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (x.property.1 i), ← Real.dist_eq]
  exact mul_le_mul_of_nonneg_left (dist_le_pi_dist _ _ j) (x.property.1 i)

theorem blend_inside (v : Fin (n+1) → simplex m) (x : simplex n) :
    Inside v (blend v x) := by
  intro p R h
  apply (blend_dist_le_sum ..).trans
  calc
    _ ≤ ∑ i, x.val i * R :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (x.property.1 i))
    _ = R := by rw [← Finset.sum_mul, x.property.2, one_mul]

def bary (n) : simplex n := BarycentricSimplex.barycenter

theorem bary_val (i : Fin (n+1)) : (bary n).val i = (n+1 : ℝ)⁻¹ := by
  change (Fintype.card (Fin (n + 1)) : ℝ)⁻¹ = (n + 1 : ℝ)⁻¹
  rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one]

theorem ratPt_bary : RatPt (bary n) :=
  fun i => ⟨(n+1 : ℚ)⁻¹, by simp [bary_val]⟩

theorem dist_bary_le {v : Fin (n+1) → simplex m} {D} (h : Mesh v D) (i) :
    dist (v i) (blend v (bary n)) ≤ shrink n * D := by
  rw [dist_comm]
  apply (blend_dist_le_sum ..).trans
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), dist_self, mul_zero, add_zero]
  calc
    _ ≤ ∑ _j ∈ Finset.univ.erase i, (n + 1 : ℝ)⁻¹ * D :=
      Finset.sum_le_sum (fun j _ => by
        rw [← bary_val j]
        exact mul_le_mul_of_nonneg_left (h j i) ((bary n).property.1 j))
    _ = _ := by
      simp [Finset.card_erase_of_mem, shrink, div_eq_mul_inv, mul_assoc]

abbrev Point (m) := {x : simplex m // RatPt x}

def vertices : Fin (m+1) → Point m := fun i => ⟨_, ratPt_vertex i⟩

def mix (v : Fin (n+1) → Point m) : C(simplex n, simplex m) :=
  blend (fun i => (v i).val)

theorem ratPt_mix (v : Fin (n+1) → Point m) {x} (hx : RatPt x) :
    RatPt (mix v x) :=
  hx.blend (fun i => (v i).property)

def center : Center (Point m) := fun _ v => ⟨_, ratPt_mix v ratPt_bary⟩

theorem contracts_center : Contracts (center (m := m)) where
  inside n v p := blend_inside (fun i => (v i).val) (bary n) p.val
  dist_le _ v _ h := dist_bary_le (v := fun i => (v i).val) h

def subpoint (w : Fin (n+1) → Point m) (p : Point n) : Point m :=
  ⟨_, ratPt_mix w p.property⟩

theorem mix_vertices : mix (vertices (m := m)) = .id _ :=
  blend_id

theorem mix_comp {k} (w : Fin (n+1) → Point m) (v : Fin (k+1) → Point n) :
    (mix w).comp (mix v) = mix (subpoint w ∘ v) :=
  blend_comp _ _

theorem comm_subpoint (w : Fin (n+1) → Point m) :
    Comm center center (subpoint w) :=
  fun k v => Subtype.ext (DFunLike.congr_fun (mix_comp w v) (bary k))

theorem subpoint_vertices (w : Fin (n+1) → Point m) :
    subpoint w ∘ vertices = w :=
  funext fun _ => Subtype.ext (blend_vertex ..)

theorem mix_face (i : Fin (n+2)) :
    mix (vertices ∘ i.succAbove) = face i :=
  (simplexMap_eq_blend i.succAbove).symm

theorem mix_comp_face (v : Fin (n+2) → Point m) (i) :
    (mix v).comp (face i) = mix (v ∘ i.succAbove) :=
  blend_comp_face _ _

/-- Subdivision is nilpotent on cochains which vanish on all
sufficiently small simplices. -/
theorem nil_center (c : Co (Point m) A (n+1))
    (h : ∀ x : simplex m, ∃ U, IsOpen U ∧ x ∈ U ∧
      ∀ v, (∀ y, mix v y ∈ U) → c v = 0) :
    Nil center c := by
  choose U ho hx hc using h
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric isCompact_univ ho
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  refine contracts_center.nil (half_pos hδ) (fun v hv => ?_)
  obtain ⟨x, hx⟩ := h (v 0).val trivial
  exact hc x v fun y => hx (Metric.mem_ball.mpr (lt_of_le_of_lt
    (blend_inside _ y _ _ (fun i => hv i 0)) (half_lt_self hδ)))

end OAI.NumberTheory.Transcendence.Betti.Subdivision

namespace OAI.NumberTheory.Transcendence.Betti.Test

open Simplicial

variable {X : Test} {A : Type} [AddCommGroup A] {m n k : ℕ} {i j : ℤ}

def LocallyZero (c : (X.cochain A).E i) : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ (res U).f i c = 0

theorem LocallyZero.degree_zero {c : (X.cochain A).E 0} (h : LocallyZero c) :
    c = 0 := by
  refine SS.ext 0 rfl (fun s => ?_)
  obtain ⟨U, -, hx, hu⟩ := h (X.eval s (vertex 0))
  exact (res_zero_iff 0 rfl c).mp hu s fun x => by
    have : Subsingleton (simplex 0) := inferInstanceAs (Subsingleton (barycentricSimplex (Fin 1)))
    rwa [Subsingleton.elim x (vertex 0)]

namespace Subdivides

open Subdivision

variable (h : X.Subdivides)

/-- Restrict a test simplex along an affine map with rational vertices. -/
def restrict (s : X.K _⦋m⦌) (v : Fin (n+1) → Point m) : X.K _⦋n⦌ :=
  OK.lift (show X.OK ((X.eval s).comp (mix v)) from
    h (X.ok_eval s) _ (fun i => (v i).property))

theorem eval_restrict (s : X.K _⦋m⦌) (v : Fin (n+1) → Point m) :
    X.eval (h.restrict s v) = (X.eval s).comp (mix v) :=
  OK.eval_lift _

private theorem ext_s {s t : X.K _⦋m⦌} (e : X.eval s = X.eval t) : s = t := X.inj m e

theorem restrict_vertices (s : X.K _⦋m⦌) :
    h.restrict s vertices = s := by
  apply ext_s
  rw [eval_restrict, mix_vertices]
  rfl

theorem restrict_restrict (s : X.K _⦋m⦌) (w : Fin (n+1) → Point m)
    (v : Fin (k+1) → Point n) :
    h.restrict (h.restrict s w) v = h.restrict s (subpoint w ∘ v) := by
  apply ext_s
  rw [eval_restrict, eval_restrict, eval_restrict,
    ContinuousMap.comp_assoc, mix_comp]

theorem δ_restrict (s : X.K _⦋m⦌) (v : Fin (n+2) → Point m) (i) :
    X.K.δ i (h.restrict s v) = h.restrict s (v ∘ i.succAbove) := by
  apply ext_s
  rw [eval_δ, eval_restrict, eval_restrict, ContinuousMap.comp_assoc, mix_comp_face]

theorem restrict_face (s : X.K _⦋n+1⦌) (i : Fin (n+2)) :
    h.restrict s (vertices ∘ i.succAbove) = X.K.δ i s := by
  rw [← h.δ_restrict, restrict_vertices]

/-- Pull back to a simplex, as a cochain on its rational points. -/
def tuple (c : (X.cochain A).E n) (s : X.K _⦋m⦌) : Co (Point m) A (n+1) :=
  fun v => SS.eval n rfl c (h.restrict s v)

theorem tuple_vertices (c : (X.cochain A).E n) (s : X.K _⦋n⦌) :
    h.tuple c s vertices = SS.eval n rfl c s :=
  congrArg _ (h.restrict_vertices s)

theorem tuple_restrict (c : (X.cochain A).E n) (s : X.K _⦋m⦌)
    (w : Fin (k+1) → Point m) :
    h.tuple c (h.restrict s w) = Subdivision.pull (subpoint w) (h.tuple c s) :=
  funext fun v => congrArg (SS.eval n rfl c) (h.restrict_restrict s w v)

theorem d_tuple (c : (X.cochain A).E n) (s : X.K _⦋m⦌) :
    d (h.tuple c s) = h.tuple (n := n+1) ((X.cochain A).d (show _ = ((n+1 : ℕ) : ℤ) from rfl) c) s := by
  funext v
  simp only [d_apply, tuple]
  rw [SS.eval_d]
  simp only [δ_restrict]

theorem nil_tuple {c : (X.cochain A).E n} (h0 : LocallyZero c)
    (s : X.K _⦋m⦌) :
    Nil center (h.tuple c s) := by
  refine nil_center _ fun x => ?_
  obtain ⟨U, ho, hx, hU⟩ := h0 (X.eval s x)
  refine ⟨_, ho.preimage (X.eval s).continuous, hx, fun v hv =>
    (res_zero_iff n rfl c).mp hU (h.restrict s v) fun y => ?_⟩
  rw [eval_restrict]
  exact hv y

def solve (c : (X.cochain A).E ((n+1 : ℕ) : ℤ)) : (X.cochain A).E n :=
  fun s => primitive center (h.tuple c s) vertices

theorem tuple_solve {c : (X.cochain A).E ((n+1 : ℕ) : ℤ)} (h0 : LocallyZero c)
    (s : X.K _⦋m⦌) :
    h.tuple (h.solve c) s = primitive center (h.tuple c s) := by
  funext v
  change primitive center (h.tuple c (h.restrict s v)) vertices = _
  rw [tuple_restrict, (comm_subpoint _).primitive_pull (h.nil_tuple h0 _),
    Subdivision.pull_apply, subpoint_vertices]

theorem d_solve {c : (X.cochain A).E ((n+1 : ℕ) : ℤ)} (h0 : LocallyZero c)
    (hc : (X.cochain A).Cycle c) :
    (X.cochain A).d (show (n : ℤ)+1 = ((n+1 : ℕ) : ℤ) from rfl) (h.solve c) = c := by
  refine SS.ext (n+1) rfl (fun s => ?_)
  have hc' : d (h.tuple c s) = 0 := by
    rw [d_tuple, hc.d_zero]
    rfl
  rw [← h.tuple_vertices, ← h.tuple_vertices c, ← d_tuple, h.tuple_solve h0,
    d_primitive hc' (h.nil_tuple h0 _)]

theorem solve_zero {c : (X.cochain A).E ((n+1 : ℕ) : ℤ)}
    (U : Set X) (hu : (res U).f _ c = 0) :
    (res U).f _ (h.solve c) = 0 := by
  refine (res_zero_iff n rfl _).mpr fun s hs => ?_
  have e : h.tuple c s = 0 := by
    funext v
    refine (res_zero_iff (n+1) rfl c).mp hu (h.restrict s v) (fun x => ?_)
    rw [eval_restrict]
    exact hs _
  change primitive center (h.tuple c s) vertices = _
  rw [e, primitive_zero]; rfl

include h

/-- Any locally zero cocycle has a primitive which vanishes on
every subset where the cocycle vanishes. -/
theorem exact (e : i+1 = j) (c : (X.cochain A).E j)
    (h0 : LocallyZero c) (hc : (X.cochain A).Cycle c) :
    ∃ b, (X.cochain A).d e b = c ∧
      ∀ U : Set X, (res U).f j c = 0 → (res U).f i b = 0 := by
  by_cases hj : 0 < j
  · lift i to ℕ using by omega
    obtain rfl : j = ((i+1 : ℕ) : ℤ) := by omega
    exact ⟨_, h.d_solve h0 hc, h.solve_zero⟩
  · have hz : c = 0 := by
      rcases (not_lt.mp hj).eq_or_lt with rfl | hj
      · exact h0.degree_zero
      · have := SS.isGE (K := X.K) (A := A) j hj
        exact Subsingleton.elim _ _
    exact ⟨0, (map_zero _).trans hz.symm, fun _ _ => map_zero _⟩

theorem acyclic (e : i+1 = j) (c : (X.cochain A).E j)
    (h0 : LocallyZero c) (hc : (X.cochain A).Cycle c) :
    ∃ b, (X.cochain A).d e b = c ∧ LocallyZero b := by
  obtain ⟨b, hb, hU⟩ := h.exact e c h0 hc
  refine ⟨b, hb, fun x => ?_⟩
  obtain ⟨U, ho, hx, hu⟩ := h0 x
  exact ⟨U, ho, hx, hU U hu⟩

open Cx in
/-- Modding out by locally zero cochains does not change cohomology. -/
theorem qiso {Y : Cx} (f : (Cx.Hom (X.cochain A) (Y)))
    (hs : ∀ k, Function.Surjective (f.f k))
    (hz : ∀ k c, f.f k c = 0 ↔ LocallyZero c) :
    f.Qiso := by
  intro k
  refine ⟨(f.H_inj_iff k).mpr ?_, (f.H_surj_iff k).mpr ?_⟩
  · rintro c hc ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := hs _ y
    obtain ⟨b, hb, -⟩ := h.acyclic (sub_add_cancel k 1)
      (c - (X.cochain A).d (sub_add_cancel k 1) a)
      ((hz k _).mp (by rw [map_sub, ← f.comm, hy, sub_self]))
      (hc.sub (cycle_d ..))
    exact ⟨b + a, by rw [map_add, hb, sub_add_cancel]⟩

  · intro y hy
    obtain ⟨c, rfl⟩ := hs k y
    obtain ⟨b, hb, h0⟩ := h.acyclic rfl ((X.cochain A).d rfl c)
      ((hz _ _).mp (by rw [← f.comm, hy.d_zero])) (cycle_d ..)
    exact ⟨c - b, by unfold Cx.Cycle; rw [map_sub, hb, sub_self],
      by rw [map_sub, (hz _ _).mpr h0, sub_zero, sub_self]; exact bdry_zero⟩

end Subdivides

end OAI.NumberTheory.Transcendence.Betti.Test

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Betti.Germ
section

/-!
# Sheaf complex of test cochains

Sheafify the complex of test cochains on a test space. Every germ
has a representative which is a cochain defined on the whole space.
Prove functoriality, and compatibility of passage to germs with
augmentation, pullback, and change of coefficients.
-/

section
noncomputable section

open CategoryTheory Simplicial TopologicalSpace Filter Topology

namespace OAI.NumberTheory.Transcendence.Betti

namespace Test

variable {X Y Z : Test} {A B : Type} [AddCommGroup A] [AddCommGroup B]
variable {i : ℤ}

abbrev subopens (X : Test) : Opens X ⥤ Test where
  obj U := X.sub U
  map i := inclusion i.le
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Test cochains, on open subspaces. -/
abbrev presheaf (X : Test) (A : Type) [AddCommGroup A] :
    (TopSite X).Objᵒᵖ ⥤ Cx where
  obj U := (X.sub U.unop).cochain A
  map i := pull A (inclusion i.unop.le)
  map_id _ := pull_id
  map_comp i j := pull_comp (inclusion j.unop.le) (inclusion i.unop.le)

/-- Sheaf of germs of test cochains. -/
def sheaf (X : Test) (A : Type) [AddCommGroup A] :
    CxSh (TopSite X) :=
  (TopSite X).assocCx (X.presheaf A)

variable {U V : Opens X} {x : X}

/-- Germ of a local cochain. -/
def germAt (hx : x ∈ U) :
    (Cx.Hom ((X.sub U).cochain A) ((X.sheaf A).stalk x)) :=
  (TopSite X).cxGerm (X.presheaf A) ⟨hx⟩

theorem germAt_inclusion (hx : x ∈ U) (h : U ≤ V) :
    (germAt hx).comp (pull A (inclusion h)) = germAt (h hx) :=
  Cx.Hom.ext fun i c => (TopSite X).cxGerm_map (X.presheaf A) h.hom ⟨hx⟩ i c

theorem good_germAt (c : ((X.sub U).cochain A).E i) :
    ((X.sheaf A).sheets i).Good (U := U) (fun _ hx => (germAt hx.down).f i c) :=
  (TopSite X).cxGerm_good (X.presheaf A) i c

/-- Germ of a cochain. -/
def germ (X : Test) (x : X) :
    (Cx.Hom (X.cochain A) ((X.sheaf A).stalk x)) :=
  (germAt (show x ∈ (⊤ : Opens X) from trivial)).comp (res _)

theorem germAt_res (hx : x ∈ U) :
    (germAt hx).comp (res (X := X) U (A := A)) = X.germ x := by
  rw [← pull_inclusion_res (show U ≤ (⊤ : Opens X) from le_top),
    ← Cx.Hom.comp_assoc, germAt_inclusion hx le_top]
  rfl

theorem germAt_res_apply (hx : x ∈ U) (c : (X.cochain A).E i) :
    (germAt hx).f i ((res U).f i c) = (X.germ x).f i c :=
  congrArg (fun f => f.f i c) (germAt_res hx)

theorem global_germ (c : (X.cochain A).E i) :
    ((X.sheaf A).sheets i).Global (fun x => (X.germ x).f i c) :=
  fun U => (good_germAt ((res U).f i c)).congr fun _ hx => germAt_res_apply hx.down c

theorem surjective_germ :
    Function.Surjective ((X.germ (A := A) x).f i) := by
  intro t
  obtain ⟨U, hx, s, rfl⟩ := (TopSite X).cxGerm_surj (X.presheaf A) i t
  obtain ⟨c, rfl⟩ := res_surjective s
  exact ⟨c, (germAt_res_apply hx.down c).symm⟩

theorem germ_eq {c d : (X.cochain A).E i} :
    (X.germ x).f i c = (X.germ x).f i d ↔
      ∃ U : Opens X, x ∈ U ∧ (res U).f i c = (res U).f i d := by
  constructor
  · intro e
    let hx : (TopSite X).ptOver (⊤ : Opens X) x := ⟨trivial⟩
    obtain ⟨V, hy, j, -, e'⟩ := ((TopSite X).cxGerm_eq (X.presheaf A) hx i _ _).mp e
    refine ⟨V, hy.down, ?_⟩
    rw [← pull_inclusion_res j.le]; exact e'
  · rintro ⟨U, hx, e⟩
    rw [← germAt_res_apply hx c, ← germAt_res_apply hx d, e]

theorem germ_zero {c : (X.cochain A).E i} :
    (X.germ x).f i c = 0 ↔ ∃ U : Opens X, x ∈ U ∧ (res U).f i c = 0 := by
  simpa using germ_eq (x := x) (c := c) (d := 0)

theorem isGE_stalk : ((X.sheaf A).stalk x).IsGE 0 := by
  intro i hi
  let : Subsingleton ((X.cochain A).E i) := SS.isGE i hi
  exact surjective_germ.subsingleton

theorem map_germ :
    (Sheets.const (TopSite X) ((X.cochain A).E i)).Map ((X.sheaf A).sheets i)
      (fun x => (X.germ x).f i) :=
  Sheets.map_from_const global_germ

def toGlobal (X : Test) (A : Type) [AddCommGroup A] :
    (Cx.Hom (X.cochain A) ((X.sheaf A).globalCx)) :=
  CxSh.toSection _ _ (fun x _ => X.germ x)
    (fun _ c => Sheets.map_from_const fun _ => global_germ c)

theorem eval_toGlobal (c : (X.cochain A).E i) (x : X) :
    ((X.sheaf A).sectionEval _ x ()).f i ((X.toGlobal A).f i c) =
      (X.germ x).f i c := rfl

/-! ### Pullback -/

abbrev comap (f : X ⟶ Y) (U : Opens Y) : Opens X := Opens.comap f.map U

abbrev onOpen (f : X ⟶ Y) (U : Opens Y) :
    X.sub (comap f U) ⟶ Y.sub U :=
  f.restrict fun _ h => h

/-- Map on stalks. -/
def stalkMap (A : Type) [AddCommGroup A] (f : X ⟶ Y) (x : X) :
    (Cx.Hom ((Y.sheaf A).stalk (f.map x)) ((X.sheaf A).stalk x)) := by
  refine (TopSite Y).germCxLift (Y.presheaf A)
    (fun U hx => (germAt (U := comap f U) hx.down).comp (pull A (onOpen f U))) ?_
  intro U V j hx i c
  have hv : x ∈ comap f V := hx.down
  have le : comap f V ≤ comap f U := fun _ h => j.le h
  have he : (pull A (onOpen f V)).comp (pull A (inclusion j.le)) =
      (pull A (inclusion le)).comp (pull A (onOpen f U)) := by
    rw [← pull_comp, ← pull_comp]; rfl
  change ((germAt hv).comp ((pull A (onOpen f V)).comp (pull A (inclusion j.le)))).f i c = _
  rw [he, ← Cx.Hom.comp_assoc, germAt_inclusion hv le]

theorem stalkMap_germAt (f : X ⟶ Y) {U : Opens Y} (hx : f.map x ∈ U) :
    (stalkMap A f x).comp (germAt hx) =
      (germAt (show x ∈ comap f U from hx)).comp (pull A (onOpen f U)) :=
  Cx.Hom.ext fun _ _ => rfl

theorem stalkMap_germ (f : X ⟶ Y) (x : X) :
    (stalkMap A f x).comp (Y.germ (f.map x)) =
      (X.germ x).comp (pull A f) := by
  unfold germ
  rw [← Cx.Hom.comp_assoc, stalkMap_germAt, Cx.Hom.comp_assoc,
    ← res_pull f (U := comap f ⊤) (W := (⊤ : Opens Y)) (fun _ h => h)]
  rfl

theorem stalkMap_germ_apply (f : X ⟶ Y) (x : X) (c : (Y.cochain A).E i) :
    (stalkMap A f x).f i ((Y.germ (f.map x)).f i c) =
      (X.germ x).f i ((pull A f).f i c) :=
  congrArg (fun g => g.f i c) (stalkMap_germ f x)

/-- Morphism of sheaves. -/
def move (A : Type) [AddCommGroup A] (f : X ⟶ Y) :
    ((TopSite.map f.map).pullCx (Y.sheaf A)).Hom (X.sheaf A) where
  app := stalkMap A f
  map i := (TopSite Y).pull_assocCx_map (Y.presheaf A) (TopSite.map f.map) i (by
    intro U c
    rw [TopSite.over_eq_chart]
    exact (good_germAt ((pull A (onOpen f U)).f i c)).map)

abbrev sites : Sites Test := topSites.pre forget

/-- The complex of germs, functorially in the test space. -/
abbrev coeffs (A : Type) [AddCommGroup A] : Coeffs sites where
  obj X := X.sheaf A
  move := move A
  move_id X := CxSh.Arrow.ext (sites.map_id X) fun x => heq_of_eq (by
    refine Cx.Hom.ext fun i t => ?_
    obtain ⟨c, rfl⟩ := surjective_germ t
    exact (stalkMap_germ_apply (𝟙 X) x c).trans (by rw [pull_id]; rfl))
  move_comp {X Y Z} f g := CxSh.Arrow.ext (sites.map_comp f g) fun x => heq_of_eq (by
    refine Cx.Hom.ext fun i t => ?_
    obtain ⟨c, rfl⟩ := surjective_germ t
    refine (stalkMap_germ_apply (f ≫ g) x c).trans ?_
    change _ = (stalkMap A f x).f i ((stalkMap A g (f.map x)).f i
      ((Z.germ (g.map (f.map x))).f i c))
    rw [stalkMap_germ_apply, stalkMap_germ_apply, pull_comp]
    rfl)

theorem coeffs_obj (X : Test) : (coeffs A).obj X = X.sheaf A := rfl

theorem coeffs_atPt (f : X ⟶ Y) (x : X) : (coeffs A).atPt f x = stalkMap A f x := rfl

/-! ### Change of coefficients -/

def sheafPost (X : Test) (u : A →+ B) : (X.sheaf A).Hom (X.sheaf B) :=
  (TopSite X).assocMap (X.presheaf A) (Q := X.presheaf B)
    ⟨fun _ => SS.post _ u, fun _ => rfl⟩

theorem sheafPost_germAt (u : A →+ B) (hx : x ∈ U) (c : ((X.sub U).cochain A).E i) :
    ((X.sheafPost u).app x).f i ((germAt hx).f i c) =
      (germAt hx).f i ((SS.post _ u).f i c) := rfl

theorem sheafPost_germ (u : A →+ B) (x : X) (c : (X.cochain A).E i) :
    ((X.sheafPost u).app x).f i ((X.germ x).f i c) =
      (X.germ x).f i ((SS.post _ u).f i c) := rfl

def coeffsPost (u : A →+ B) : (coeffs A).Hom (coeffs B) where
  app X := X.sheafPost u
  commute {X Y} f x := by
    change (stalkMap B f x).comp ((Y.sheafPost u).app (f.map x)) =
      ((X.sheafPost u).app x).comp (stalkMap A f x)
    refine Cx.Hom.ext fun i t => ?_
    obtain ⟨c, rfl⟩ := surjective_germ t
    rw [Cx.Hom.comp_f, Cx.Hom.comp_f, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
      sheafPost_germ, stalkMap_germ_apply, stalkMap_germ_apply, sheafPost_germ]
    rfl

end Test

/-! ### Augmentation -/

namespace SS

variable {K L : SSet.{0}} {A B : Type} [AddCommGroup A] [AddCommGroup B]

def augTerm (K : SSet.{0}) (i : ℤ) : (Cx.single 0 A).E i →+ (cochain A K).E i where
  toFun a _ := Cx.single.val a
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Augmentation as a cochain map. -/
def augMap (A : Type) [AddCommGroup A] (K : SSet.{0}) : (Cx.Hom (Cx.single 0 A) (cochain A K)) where
  f := augTerm K
  comm {i j} h a := by
    rw [Cx.single.d, AddMonoidHom.zero_apply, map_zero]
    by_cases hi : i = 0
    · subst i; exact (cycle_aug (Cx.single.val a)).d_zero h
    · let := Cx.single.subsingleton (A := A) hi
      rw [Subsingleton.elim a 0, map_zero, map_zero]

theorem augMap_apply (a : A) : (augMap A K).f 0 (Cx.single.mk 0 a) = aug K a := rfl

theorem pull_augMap (f : K ⟶ L) :
    (pull A f).comp (augMap A L) = augMap A K := rfl

theorem post_augMap (u : A →+ B) :
    (post K u).comp (augMap A K) = (augMap B K).comp (Cx.single.map 0 u) := rfl

end SS

namespace Test

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

abbrev constants (A : Type) [AddCommGroup A] : Coeffs sites :=
  Coeffs.const sites (Cx.single 0 A)

/-- Augmentation by constant sheaf. -/
def sheafAug (X : Test) (A : Type) [AddCommGroup A] :
    (CxSh.const (TopSite X) (Cx.single 0 A)).Hom (X.sheaf A) where
  app x := (X.germ x).comp (SS.augMap A X.K)
  map _ := Sheets.map_from_const fun _ => global_germ _

theorem sheafAug_app (X : Test) (x : X) :
    (X.sheafAug A).app x = (X.germ x).comp (SS.augMap A X.K) := rfl

def coeffsAug (A : Type) [AddCommGroup A] :
    (constants A).Hom (coeffs A) where
  app X := X.sheafAug A
  commute {X Y} f x := by
    change (stalkMap A f x).comp ((Y.sheafAug A).app (f.map x)) = _
    rw [sheafAug_app, ← Cx.Hom.comp_assoc, stalkMap_germ]; rfl

theorem coeffsPost_aug (u : A →+ B) :
    (coeffsPost u).comp (coeffsAug A) =
      (coeffsAug B).comp (Coeffs.Hom.const _ (Cx.single.map 0 u)) := by
  apply Coeffs.Hom.ext; intro; rfl

end Test

/-! ### Embeddings -/

namespace Test

variable {X Y Z : Test} {A : Type} [AddCommGroup A]
variable {f : X ⟶ Y} {g : Y ⟶ Z} {i : ℤ} {n : ℕ}

/-- A map reflects admissibility of simplices. -/
def Reflects (f : X ⟶ Y) : Prop :=
  ∀ ⦃m⦄ (s : C(simplex m, X)), Y.OK (f.map.comp s) → X.OK s

theorem Reflects.comp (hf : Reflects f) (hg : Reflects g) : Reflects (f ≫ g) :=
  fun _ s hs => hf s (hg _ hs)

theorem Reflects.of_comp (h : Reflects (f ≫ g)) : Reflects f :=
  fun _ s hs => h s (g.ok hs)

theorem reflects_val (X : Test) (U : Set X) : Reflects (X.val U) :=
  fun _ s hs => (ok_sub s).mpr hs

theorem reflects_all {Z : Type} [TopologicalSpace Z] (f : all Z ⟶ Y) :
    Reflects f :=
  fun _ s _ => ok_all s

theorem Reflects.in_image_iff (hf : Reflects f) (he : IsEmbedding f.map)
    (U : Set X) (s : Y.K _⦋n⦌) :
    Y.In (f.map '' U) s ↔ ∃ t, X.In U t ∧ f.app.app _ t = s := by
  constructor
  · intro hs
    choose t ht e using hs
    let c : C(simplex n, X) := ⟨t, he.continuous_iff.mpr ((Y.eval s).continuous.congr
      (fun z => (e z).symm))⟩
    have hc : f.map.comp c = Y.eval s := ContinuousMap.ext e

    obtain ⟨r, hr⟩ := hf c (hc.symm ▸ Y.ok_eval s)
    exact ⟨r, fun z => by rw [hr]; exact ht z, Y.inj n
      ((f.eval_app r).trans (hr.symm ▸ hc))⟩
  · rintro ⟨t, ht, rfl⟩
    exact ht.map f (Set.mapsTo_image _ _)

theorem Reflects.in_range_iff (hf : Reflects f) (he : IsEmbedding f.map)
    (s : Y.K _⦋n⦌) :
    Y.In (Set.range f.map) s ↔ s ∈ Set.range (f.app.app _) := by
  rw [← Set.image_univ, hf.in_image_iff he]
  exact exists_congr fun _ => and_iff_right (fun _ => trivial)

theorem Reflects.res_pull_eq_iff (hf : Reflects f) (he : IsEmbedding f.map)
    (U : Set X) (c d : (Y.cochain A).E i) :
    (res U).f i ((pull A f).f i c) = (res U).f i ((pull A f).f i d) ↔
      (res (f.map '' U)).f i c = (res (f.map '' U)).f i d := by
  cases i with
  | negSucc _ => exact ⟨fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  | ofNat n =>
    rw [res_eq_iff n (show _ = Int.ofNat n from rfl), res_eq_iff n (show _ = Int.ofNat n from rfl)]
    constructor
    · intro h s hs
      obtain ⟨t, ht, rfl⟩ := (hf.in_image_iff he U s).mp hs
      exact h t ht
    · intro h t ht
      exact h _ (ht.map f (Set.mapsTo_image _ _))

theorem Reflects.pull_eq_iff (hf : Reflects f) (he : IsEmbedding f.map)
    (c d : (Y.cochain A).E i) :
    (pull A f).f i c = (pull A f).f i d ↔
      (res (Set.range f.map)).f i c = (res (Set.range f.map)).f i d := by
  rw [← Set.image_univ, ← hf.res_pull_eq_iff he]
  exact res_univ_injective.eq_iff.symm

theorem Reflects.bijective_pull (hf : Reflects f) (he : IsHomeomorph f.map) :
    Function.Bijective ((pull A f).f i) := by
  refine ⟨fun c d e => ?_, pull_surjective _ he.bijective.1⟩
  rw [hf.pull_eq_iff he.isEmbedding, Set.range_eq_univ.mpr he.bijective.2] at e
  exact res_univ_injective e

theorem surjective_stalkMap (hf : Function.Injective f.map) (x : X) :
    Function.Surjective ((stalkMap A f x).f i) := by
  intro t
  obtain ⟨c, rfl⟩ := surjective_germ t
  obtain ⟨d, rfl⟩ := pull_surjective _ hf c
  exact ⟨_, stalkMap_germ_apply f x d⟩

theorem Reflects.bijective_stalkMap (hf : Reflects f) (he : IsOpenEmbedding f.map) (x : X) :
    Function.Bijective ((stalkMap A f x).f i) := by
  refine ⟨fun s t e => ?_, surjective_stalkMap he.isEmbedding.injective _⟩
  obtain ⟨c, rfl⟩ := surjective_germ s
  obtain ⟨d, rfl⟩ := surjective_germ t
  rw [stalkMap_germ_apply, stalkMap_germ_apply] at e
  obtain ⟨U, hx, e⟩ := germ_eq.mp e
  exact germ_eq.mpr ⟨⟨_, he.isOpenMap _ U.isOpen⟩, Set.mem_image_of_mem _ hx,
    (hf.res_pull_eq_iff he.isEmbedding U c d).mp e⟩

end Test

end OAI.NumberTheory.Transcendence.Betti

end
end
end

-- OAI.NumberTheory.Transcendence.Lefschetz.TopCart
section

/-! # Cartesian squares of spaces

`OAI.NumberTheory.Transcendence.TopCart` is a form of `IsPullback` convenient when working
with bare functions and concrete criteria. Includes the bridge for `TopCat`.
-/
section

open Set Function Topology Filter

namespace OAI.NumberTheory.Transcendence

variable {X Y Z W T : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W] [TopologicalSpace T]

/-- Cartesian square of spaces; same orientation/conventions as `IsPullback`. -/
structure TopCart (f : X → Y) (g : X → Z) (j : Y → W) (q : Z → W) : Prop where
  comm x : j (f x) = q (g x)
  isEmbedding : IsEmbedding (fun x ↦ (f x, g x))
  lift (y : Y) (z : Z) (hyz : j y = q z) : ∃ x, f x = y ∧ g x = z
  continuous_j : Continuous j
  continuous_q : Continuous q

namespace TopCart

variable {f : X → Y} {g : X → Z} {j : Y → W} {q : Z → W}

section
variable (s : TopCart f g j q)
include s

lemma w : j ∘ f = q ∘ g := funext s.comm

lemma continuous_f : Continuous f := s.isEmbedding.continuous.fst
lemma continuous_g : Continuous g := s.isEmbedding.continuous.snd

lemma continuous_iff (k : T → X) :
    Continuous k ↔ Continuous (f ∘ k) ∧ Continuous (g ∘ k) :=
  s.isEmbedding.continuous_iff.trans ⟨fun h ↦ ⟨h.fst, h.snd⟩, fun h ↦ h.1.prodMk h.2⟩

lemma tendsto_iff {A : Type*} {k : A → X} {l : Filter A} {x : X} :
    Tendsto k l (𝓝 x) ↔ Tendsto (f ∘ k) l (𝓝 (f x)) ∧ Tendsto (g ∘ k) l (𝓝 (g x)) :=
  s.isEmbedding.tendsto_nhds_iff.trans
    ⟨fun h ↦ ⟨h.fst_nhds, h.snd_nhds⟩, fun h ↦ h.1.prodMk_nhds h.2⟩

lemma le_nhds {l : Filter X} {x : X} (hf : Tendsto f l (𝓝 (f x))) (hg : Tendsto g l (𝓝 (g x))) :
    l ≤ 𝓝 x :=
  tendsto_id'.mp (s.tendsto_iff.mpr ⟨hf, hg⟩)

lemma ext {x x' : X} (hf : f x = f x') (hg : g x = g x') : x = x' :=
  s.isEmbedding.injective (Prod.ext hf hg)

/-- Continuous lift. -/
noncomputable def glue (a : C(T, Y)) (b : C(T, Z)) (h : ∀ t, j (a t) = q (b t)) : C(T, X) where
  toFun t := (s.lift _ _ (h t)).choose
  continuous_toFun := (s.continuous_iff _).mpr
    ⟨a.continuous.congr fun t ↦ (s.lift _ _ (h t)).choose_spec.1.symm,
     b.continuous.congr fun t ↦ (s.lift _ _ (h t)).choose_spec.2.symm⟩

lemma f_glue (a : C(T, Y)) (b : C(T, Z)) (h) (t : T) :
    f (s.glue a b h t) = a t :=
  (s.lift _ _ (h t)).choose_spec.1

lemma g_glue (a : C(T, Y)) (b : C(T, Z)) (h) (t : T) :
    g (s.glue a b h t) = b t :=
  (s.lift _ _ (h t)).choose_spec.2

lemma flip : TopCart g f q j where
  comm x := (s.comm x).symm
  isEmbedding := (Homeomorph.prodComm _ _).isEmbedding.comp s.isEmbedding
  lift z y h := by obtain ⟨x, a, b⟩ := s.lift _ _ h.symm; exact ⟨x, b, a⟩
  continuous_j := s.continuous_q
  continuous_q := s.continuous_j

end

private lemma inducing (cf : Continuous f)
    (h : ∀ (x : X) (l : Filter X), Tendsto f l (𝓝 (f x)) → l ≤ 𝓝 x) : IsInducing f :=
  isInducing_iff_nhds.mpr fun x ↦ le_antisymm
    (map_le_iff_le_comap.mp (cf.tendsto x)) (h x _ map_comap_le)

lemma mk' (w : ∀ x, j (f x) = q (g x))
    (cf : Continuous f) (cg : Continuous g) (cj : Continuous j) (cq : Continuous q)
    (top : ∀ (x : X) (l : Filter X),
      Tendsto f l (𝓝 (f x)) → Tendsto g l (𝓝 (g x)) → l ≤ 𝓝 x)
    (ext : ∀ x x', f x = f x' → g x = g x' → x = x')
    (lift : ∀ y z, j y = q z → ∃ x, f x = y ∧ g x = z) : TopCart f g j q :=
  ⟨w, ⟨inducing (cf.prodMk cg) (fun x l h ↦ top x l h.fst_nhds h.snd_nhds),
    fun _ _ h ↦ ext _ _ (congrArg Prod.fst h) (congrArg Prod.snd h)⟩,
    lift, cj, cq⟩

lemma pullback (cj : Continuous j) (cq : Continuous q) :
    TopCart (fun x : {p : Y × Z // j p.1 = q p.2} ↦ x.val.1)
      (fun x ↦ x.val.2) j q :=
  ⟨fun x ↦ x.2, IsEmbedding.subtypeVal,
    fun y z e ↦ ⟨⟨(y, z), e⟩, rfl, rfl⟩, cj, cq⟩

lemma of_isEmbedding (ef : IsEmbedding f) (eq : IsEmbedding q) (cj : Continuous j)
    (w : ∀ x, j (f x) = q (g x)) (h : j ⁻¹' range q ⊆ range f) : TopCart f g j q := by
  have cg := eq.continuous_iff.mpr ((cj.comp ef.continuous).congr w)
  refine ⟨w, .of_comp (ef.continuous.prodMk cg) continuous_fst ef, ?_, cj, eq.continuous⟩
  intro y z e
  obtain ⟨x, rfl⟩ := h (show j y ∈ range q from ⟨z, e.symm⟩)
  exact ⟨x, rfl, eq.injective ((w x).symm.trans e)⟩

lemma of_isHomeomorph (ef : IsHomeomorph f) (eq : IsHomeomorph q) (cj : Continuous j)
    (w : ∀ x, j (f x) = q (g x)) : TopCart f g j q :=
  of_isEmbedding ef.isEmbedding eq.isEmbedding cj w (fun _ _ ↦ ef.surjective _)

lemma id_horiz (cj : Continuous j) : TopCart id j j id :=
  of_isHomeomorph .id .id cj fun _ ↦ rfl

lemma subtype (cj : Continuous j) (s : Set W) :
    TopCart (Subtype.val : j ⁻¹' s → Y)
      (fun x ↦ (⟨j x.val, x.property⟩ : s)) j Subtype.val :=
  of_isEmbedding .subtypeVal .subtypeVal cj (fun _ ↦ rfl) (by simp; exact fun _ h ↦ h)

section Pasting
variable {V : Type*} [TopologicalSpace V]
  {k : Y → T} {p : W → V} {r : T → V}

lemma paste_horiz (l : TopCart f g j q) (s : TopCart k j r p) :
    TopCart (k ∘ f) g r (p ∘ q) := by
  refine mk' (fun x ↦ (s.comm _).trans (congrArg p (l.comm x)))
    (s.continuous_f.comp l.continuous_f) l.continuous_g s.continuous_j
    (s.continuous_q.comp l.continuous_q) ?_ ?_ ?_
  · intro x _ hk hg
    refine l.le_nhds (s.tendsto_iff.mpr ⟨hk, ?_⟩) hg
    rw [l.w, l.comm]
    exact (l.continuous_q.tendsto _).comp hg
  · intro x x' hk hg
    exact l.ext (s.ext hk (by rw [l.comm, l.comm, hg])) hg
  · intro t z e
    obtain ⟨y, hy, hy'⟩ := s.lift t (q z) e
    obtain ⟨x, rfl, hx⟩ := l.lift y z hy'
    exact ⟨x, hy, hx⟩

lemma of_right (h : TopCart (k ∘ f) g r (p ∘ q)) (s : TopCart k j r p)
    (cq : Continuous q) (w : ∀ x, j (f x) = q (g x)) : TopCart f g j q := by
  refine mk' w ((s.continuous_iff _).mpr
    ⟨h.continuous_f, (cq.comp h.continuous_g).congr fun x ↦ (w x).symm⟩)
    h.continuous_g s.continuous_g cq
    (fun _ _ hf ↦ h.le_nhds ((s.continuous_f.tendsto _).comp hf))
    (fun _ _ hf ↦ h.ext (congrArg k hf)) ?_
  intro y z e
  obtain ⟨x, hk, rfl⟩ := h.lift (k y) z ((s.comm y).trans (congrArg p e))
  exact ⟨x, s.ext hk ((w x).trans e.symm), rfl⟩

variable {b : Z → T}

lemma paste_vert (l : TopCart f g j q) (s : TopCart q b p r) :
    TopCart f (b ∘ g) (p ∘ j) r :=
  (l.flip.paste_horiz s.flip).flip

lemma of_bot (h : TopCart f (b ∘ g) (p ∘ j) r) (s : TopCart q b p r)
    (cj : Continuous j) (w : ∀ x, j (f x) = q (g x)) : TopCart f g j q :=
  (h.flip.of_right s.flip cj (fun x ↦ (w x).symm)).flip

end Pasting

/-! ## Properties stable under base change -/

section
variable (s : TopCart f g j q)
include s

lemma image_preimage (A : Set Z) : f '' (g ⁻¹' A) = j ⁻¹' (q '' A) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, (s.comm x).symm⟩
  · rintro ⟨z, hz, e⟩
    obtain ⟨x, rfl, rfl⟩ := s.lift y z e.symm
    exact ⟨x, hz, rfl⟩

lemma range_f : range f = j ⁻¹' range q := by simpa using s.image_preimage univ

lemma surjective_f (h : Surjective q) : Surjective f := fun y ↦
  show y ∈ range f from s.range_f.symm ▸ h (j y)

lemma injective_f (h : Injective q) : Injective f := fun _ _ e ↦
  s.ext e (h (by rw [← s.comm, ← s.comm, e]))

lemma isInducing_f (h : IsInducing q) : IsInducing f := by
  refine inducing s.continuous_f (fun x _ hf ↦ s.le_nhds hf (h.tendsto_nhds_iff.mpr ?_))
  rw [← s.w, ← s.comm]
  exact (s.continuous_j.tendsto _).comp hf

lemma isEmbedding_f (h : IsEmbedding q) : IsEmbedding f :=
  ⟨s.isInducing_f h.isInducing, s.injective_f h.injective⟩

lemma isHomeomorph_f (h : IsHomeomorph q) : IsHomeomorph f :=
  isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨s.isEmbedding_f h.isEmbedding, s.surjective_f h.surjective⟩

lemma isHomeomorph_f_of_isEmbedding (h : IsEmbedding q) (h' : range j ⊆ range q) :
    IsHomeomorph f :=
  isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨s.isEmbedding_f h, fun y ↦ show y ∈ range f from s.range_f.symm ▸ h' ⟨y, rfl⟩⟩

lemma isClosedEmbedding_f (h : IsClosedEmbedding q) : IsClosedEmbedding f :=
  ⟨s.isEmbedding_f h.isEmbedding, s.range_f.symm ▸ h.isClosed_range.preimage s.continuous_j⟩

lemma isOpenEmbedding_f (h : IsOpenEmbedding q) : IsOpenEmbedding f :=
  ⟨s.isEmbedding_f h.isEmbedding, s.range_f.symm ▸ h.isOpen_range.preimage s.continuous_j⟩

lemma isLocalHomeomorph_f (h : IsLocalHomeomorph q) : IsLocalHomeomorph f := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict] at h ⊢
  intro x
  obtain ⟨A, hA, e⟩ := h (g x)
  exact ⟨g ⁻¹' A, s.continuous_g.continuousAt hA,
    ((subtype s.continuous_g A).paste_horiz s).isOpenEmbedding_f e⟩

lemma isProperMap_f (h : IsProperMap q) : IsProperMap f := by
  refine isProperMap_iff_ultrafilter.mpr ⟨s.continuous_f, ?_⟩
  intro l y hy
  have ht : Tendsto (q ∘ g) (l : Filter X) (𝓝 (j y)) :=
    s.w ▸ (s.continuous_j.tendsto _).comp hy
  have ht' : Tendsto q (l.map g : Filter Z) (𝓝 (j y)) := tendsto_map'_iff.mpr ht
  obtain ⟨z, hz, hg⟩ := (isProperMap_iff_ultrafilter.mp h).2 ht'
  obtain ⟨x, rfl, rfl⟩ := s.lift y z hz.symm
  exact ⟨x, rfl, s.le_nhds hy hg⟩

lemma isSeparatedMap_f (h : IsSeparatedMap q) : IsSeparatedMap f := by
  intro x x' e ne
  obtain ⟨A, A', o, o', hx, hx', d⟩ := h (g x) (g x')
    (by rw [← s.comm, ← s.comm, e]) (fun e' ↦ ne (s.ext e e'))
  exact ⟨_, _, o.preimage s.continuous_g, o'.preimage s.continuous_g, hx, hx', d.preimage g⟩

lemma mem_nhds_iff {x : X} {A : Set X} :
    A ∈ 𝓝 x ↔ ∃ B ∈ 𝓝 (f x), ∃ C ∈ 𝓝 (g x), f ⁻¹' B ∩ g ⁻¹' C ⊆ A := by
  constructor
  · rw [s.isEmbedding.isInducing.nhds_eq_comap]
    rintro ⟨D, hD, h⟩
    obtain ⟨B, hB, C, hC, e⟩ := mem_nhds_prod_iff.mp hD
    exact ⟨_, hB, _, hC, fun _ h' ↦ h (e h')⟩
  · rintro ⟨_, hB, _, hC, e⟩
    exact mem_of_superset
      (inter_mem (s.continuous_f.continuousAt hB) (s.continuous_g.continuousAt hC)) e

lemma isOpenMap_f (h : IsOpenMap q) : IsOpenMap f := by
  intro A hA
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨B, hB, C, hC, e⟩ := s.mem_nhds_iff.mp (hA.mem_nhds hx)
  have : q '' C ∈ 𝓝 (j (f x)) := by rw [s.comm]; exact h.image_mem_nhds hC
  refine mem_of_superset (inter_mem hB (s.continuous_j.continuousAt this)) ?_
  rw [← s.image_preimage]
  rintro _ ⟨hy, x', hx', rfl⟩
  exact ⟨x', e ⟨hy, hx'⟩, rfl⟩

end

/-! ## Comparison of fiber products -/

lemma precomp_iff (s : TopCart f g j q) (k : T → X) :
    TopCart (f ∘ k) (g ∘ k) j q ↔ IsHomeomorph k := by
  constructor
  · intro h
    exact (h.of_right (p := q) s continuous_id (fun _ ↦ rfl)).isHomeomorph_f .id
  · intro h
    exact (of_isHomeomorph h .id s.continuous_g (fun _ ↦ rfl)).paste_horiz s

lemma glue_isHomeomorph_iff (s : TopCart f g j q)
    (a : C(T, Y)) (b : C(T, Z)) (h : ∀ t, j (a t) = q (b t)) :
    IsHomeomorph (s.glue a b h) ↔ TopCart a b j q := by
  rw [← s.precomp_iff, comp_def, comp_def,
    funext (s.f_glue a b h), funext (s.g_glue a b h)]

noncomputable def homeo (s : TopCart f g j q) :
    X ≃ₜ {p : Y × Z // j p.1 = q p.2} :=
  IsHomeomorph.homeomorph (fun x ↦ ⟨(f x, g x), s.comm x⟩)
    (((pullback s.continuous_j s.continuous_q).precomp_iff _).mp s)

lemma homeo_apply (s : TopCart f g j q) (x : X) :
    s.homeo x = ⟨(f x, g x), s.comm x⟩ := rfl

/-! ## Bridge for `TopCat` -/

open CategoryTheory Limits

universe u
variable {A B C D : TopCat.{u}}
    {a : A ⟶ B} {b : A ⟶ C} {c : B ⟶ D} {d : C ⟶ D}

lemma isPullback (s : TopCart a b c d) : IsPullback a b c d := by
  let l (t : PullbackCone c d) : t.pt ⟶ A := TopCat.ofHom
    (s.glue t.fst.hom t.snd.hom (ConcreteCategory.congr_hom t.condition))
  have la (t) : l t ≫ a = t.fst :=
    TopCat.ext (s.f_glue _ _ (ConcreteCategory.congr_hom t.condition))
  have lb (t) : l t ≫ b = t.snd :=
    TopCat.ext (s.g_glue _ _ (ConcreteCategory.congr_hom t.condition))
  refine IsPullback.of_isLimit' ⟨TopCat.ext s.comm⟩ (PullbackCone.IsLimit.mk _ l la lb ?_)
  intro t h ha hb
  exact TopCat.ext fun x ↦ s.ext
    (ConcreteCategory.congr_hom (ha.trans (la t).symm) x)
    (ConcreteCategory.congr_hom (hb.trans (lb t).symm) x)

lemma of_isPullback (h : IsPullback a b c d) : TopCart a b c d := by
  let U := TopCat.of {p : B × C // c p.1 = d p.2}
  let k : U ⟶ B := TopCat.ofHom ⟨_, continuous_subtype_val.fst⟩
  let r : U ⟶ C := TopCat.ofHom ⟨_, continuous_subtype_val.snd⟩
  have s : TopCart k r c d := pullback c.hom.continuous d.hom.continuous
  let e := h.isoIsPullback B C s.isPullback
  have ha : e.hom ≫ k = a := h.isoIsPullback_hom_fst B C s.isPullback
  have hb : e.hom ≫ r = b := h.isoIsPullback_hom_snd B C s.isPullback
  rw [← ha, ← hb]
  exact (s.precomp_iff _).mpr (TopCat.homeoOfIso e).isHomeomorph

lemma iff_isPullback : TopCart a b c d ↔ IsPullback a b c d :=
  ⟨isPullback, of_isPullback⟩

end TopCart
end OAI.NumberTheory.Transcendence

end
end

-- OAI.NumberTheory.Transcendence.Geo.Betti.Interior
section

/-!
# Excision for interior covers

For test cochains and ordinary singular cochains. We work with
embeddings of spaces, covering by the interiors of their images.
-/

section
noncomputable section

open CategoryTheory Simplicial Topology Set

namespace OAI.NumberTheory.Transcendence.Betti

open Cx

/-! ### Algebra -/

/-- Surjective chain map with acyclic kernel. -/
theorem qiso_of_surj_kernel {M N : Cx} (a : (Cx.Hom (M) (N)))
    (hs : ∀ i, Function.Surjective (a.f i))
    (he : ∀ i x, M.Cycle x → a.f i x = 0 →
      ∃ y, M.d (sub_add_cancel i 1) y = x ∧ a.f _ y = 0) :
    a.Qiso := by
  refine fiber.acyclic_iff.mp fun i => exact_iff.mpr ?_
  intro c hc
  obtain ⟨hm, hn⟩ := (fiber.cycle_iff _).mp hc
  obtain ⟨x, hx⟩ := hs _ (fiber.snd c)
  obtain ⟨y, hy, hy0⟩ := he i (fiber.fst c - M.d (sub_add_cancel i 1) x)
    (hm.sub (cycle_d ..)) (by rw [map_sub, ← a.comm, hx, hn, sub_self])
  refine ⟨fiber.mk (y + x) 0, fiber.ext ?_ ?_⟩
  · rw [fiber.fst_d, fiber.fst_mk, map_add, hy, sub_add_cancel]
  · simp [hy0, hx]

private theorem fiber_square {M N M' N' : Cx} {a : (Cx.Hom (M) (N))} {a' : (Cx.Hom (M') (N'))}
    {u : (Cx.Hom (M) (M'))} {v : (Cx.Hom (N) (N'))} (w : a'.comp u = v.comp a)
    (hu : ∀ i, Function.Surjective (u.f i)) (hv : ∀ i, Function.Surjective (v.f i))
    (hl : ∀ i y, v.f i y = 0 → ∃ x, a.f i x = y ∧ u.f i x = 0)
    (he : ∀ i x, M.Cycle x → a.f i x = 0 → u.f i x = 0 →
      ∃ y, M.d (sub_add_cancel i 1) y = x ∧ a.f _ y = 0 ∧ u.f _ y = 0) :
    (fiber.map u v w).Qiso := by
  refine qiso_of_surj_kernel _ (fun _ => (hu _).prodMap (hv _)) ?_
  intro i c hc h0
  obtain ⟨hm, hn⟩ := (fiber.cycle_iff _).mp hc
  have hm0 : u.f i (fiber.fst c) = 0 := congrArg fiber.fst h0
  have hn0 : v.f _ (fiber.snd c) = 0 := congrArg fiber.snd h0
  obtain ⟨x, hx, hx0⟩ := hl _ _ hn0

  obtain ⟨y, hy, hay, huy⟩ := he i (fiber.fst c - M.d (sub_add_cancel i 1) x)
    (hm.sub (cycle_d ..)) (by rw [map_sub, ← a.comm, hx, hn, sub_self])
    (by rw [map_sub, ← u.comm, hx0, map_zero, hm0, sub_self])
  refine ⟨fiber.mk (y + x) 0, fiber.ext ?_ ?_, ?_⟩
  · rw [fiber.fst_d, fiber.fst_mk, map_add, hy, sub_add_cancel]
  · simp [hay, hx]
  · apply fiber.ext <;> simp [huy, hx0]

/-! ### Extension with vanishing -/

namespace Test

variable {X Y : Test} {A : Type} [AddCommGroup A] {i : ℤ}

theorem extend_vanishing {j : X ⟶ Y} (hj : Function.Injective j.map)
    {W : Set Y} (c : (X.cochain A).E i) (hc : (res (j.map ⁻¹' W)).f i c = 0) :
    ∃ d, (pull A j).f i d = c ∧ (res W).f i d = 0 := by
  classical
  cases i with
  | negSucc _ => exact ⟨0, Subsingleton.elim .., map_zero _⟩
  | ofNat n =>
    obtain ⟨b, hb⟩ := pull_surjective _ hj c
    refine ⟨fun s => if Y.In W s then 0 else b s, ?_, ?_⟩
    · suffices ∀ s : X.K _⦋n⦌,
          (if Y.In W (j.app.app _ s) then 0 else b (j.app.app _ s)) = c s
        from funext this
      intro s
      split
      · rename_i hs
        have h : X.In (j.map ⁻¹' W) s := by
          intro x
          have := hs x
          rw [j.eval_app] at this
          exact this
        exact ((res_zero_iff n rfl c).mp hc s h).symm
      · exact congrFun hb s
    · exact (res_zero_iff n rfl _).mpr fun _ hs => ite_eq_left hs

theorem Reflects.pull_zero_iff {f : X ⟶ Y} (hf : Reflects f)
    (he : IsEmbedding f.map) (c : (Y.cochain A).E i) :
    (pull A f).f i c = 0 ↔ (res (range f.map)).f i c = 0 := by
  simpa using hf.pull_eq_iff he c 0

/-! ### Excision -/

theorem locallyZero_interior {U V : Set Y}
    (h : ∀ y, y ∈ interior U ∨ y ∈ interior V)
    (c : (Y.cochain A).E i) (hu : (res U).f i c = 0) (hv : (res V).f i c = 0) :
    LocallyZero c := by
  intro y
  rcases h y with h | h
  · exact ⟨_, isOpen_interior, h, res_zero_mono hu interior_subset⟩
  · exact ⟨_, isOpen_interior, h, res_zero_mono hv interior_subset⟩

variable {D E : Test}

/-- Relative pull is a quasi-isomorphism for a cover by
two embeddings whose interiors cover. We assume admissibility
is induced from that of the target. -/
theorem interior_qiso (u : D ⟶ X) (v : E ⟶ Y) (f : X ⟶ Y) (g : D ⟶ E)
    (hc : TopCart u.map g.map f.map v.map)
    (hv : IsEmbedding v.map) (hf : IsEmbedding f.map)
    (h : ∀ y, y ∈ interior (range v.map) ∨ y ∈ interior (range f.map))
    (rv : Reflects v) (rf : Reflects f) (rg : Reflects g)
    (hs : Y.Subdivides)
    (w : (pull A u).comp (pull A f) = (pull A g).comp (pull A v)) :
    (fiber.map _ _ w).Qiso := by
  have hg := hc.flip.isEmbedding_f hf
  refine fiber_square w (fun _ => pull_surjective _ hf.injective)
    (fun _ => pull_surjective _ hg.injective) ?_ ?_
  · intro i c hz
    obtain ⟨d, hd, hd0⟩ := extend_vanishing hv.injective (W := range f.map) c
      (by rw [← hc.flip.range_f]; exact (rg.pull_zero_iff hg c).mp hz)
    exact ⟨d, hd, (rf.pull_zero_iff hf d).mpr hd0⟩

  · intro i c hd hzv hzf
    rw [rv.pull_zero_iff hv] at hzv
    rw [rf.pull_zero_iff hf] at hzf
    obtain ⟨b, hb, h0⟩ := hs.exact (sub_add_cancel i 1) c
      (locallyZero_interior h c hzv hzf) hd
    exact ⟨b, hb, (rv.pull_zero_iff hv b).mpr (h0 _ hzv),
      (rf.pull_zero_iff hf b).mpr (h0 _ hzf)⟩

end Test

variable {A : Type} [AddCommGroup A]
variable {X Y D E : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace D] [TopologicalSpace E]

private abbrev asTest (f : C(X, Y)) : Test.all X ⟶ Test.all Y :=
  Test.singular.map (TopCat.ofHom f)

theorem relPull_interior (u : C(D, X)) (v : C(E, Y)) (f : C(X, Y)) (g : C(D, E))
    (hc : TopCart u g f v)
    (hv : IsEmbedding v) (hf : IsEmbedding f)
    (h : ∀ y, y ∈ interior (range v) ∨ y ∈ interior (range f)) :
    (relPull A u v f g (ContinuousMap.ext hc.comm)).Qiso :=
  Test.interior_qiso (asTest u) (asTest v) (asTest f) (asTest g) hc hv hf h
    (Test.reflects_all _) (Test.reflects_all _) (Test.reflects_all _)
    Test.subdivides_all (by
      rw [← Test.pull_comp, ← Test.pull_comp]
      exact congrArg _ (Test.Hom.ext (ContinuousMap.ext hc.comm)))

theorem relPull_opens (u : C(D, X)) (v : C(E, Y)) (f : C(X, Y)) (g : C(D, E))
    (hc : TopCart u g f v)
    (hv : IsOpenEmbedding v) (hf : IsOpenEmbedding f)
    (h : ∀ y, y ∈ range v ∨ y ∈ range f) :
    (relPull A u v f g (ContinuousMap.ext hc.comm)).Qiso :=
  relPull_interior u v f g hc hv.isEmbedding hf.isEmbedding
    (by rw [hv.isOpen_range.interior_eq, hf.isOpen_range.interior_eq]; exact h)

theorem topCart_inter (U V : Set X) :
    TopCart (inclusion (inter_subset_left (s := U) (t := V)))
      (inclusion inter_subset_right) Subtype.val Subtype.val := by
  refine TopCart.of_isEmbedding (.inclusion _) .subtypeVal continuous_subtype_val
    (fun _ => rfl) ?_
  rw [Subtype.range_coe]
  exact fun x hx => ⟨⟨x, x.property, hx⟩, rfl⟩

/-- Restrict from `(X,V)` to `(U,U∩V)`. -/
theorem relPull_inter (U V : Set X) (h : interior U ∪ interior V = univ) :
    (relPull A (.inclusion (inter_subset_left (s := U) (t := V))) (Test.cmVal V)
      (Test.cmVal U) (.inclusion inter_subset_right) rfl).Qiso :=
  relPull_interior _ _ _ _ (topCart_inter U V) .subtypeVal .subtypeVal (by
    change ∀ x : X, x ∈ interior (range (Subtype.val : V → X)) ∨
      x ∈ interior (range (Subtype.val : U → X))
    rw [Subtype.range_coe, Subtype.range_coe]
    exact fun x => Or.symm (show x ∈ interior U ∪ interior V from h.symm ▸ mem_univ _))

end OAI.NumberTheory.Transcendence.Betti

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Betti.Units
section

/-!
# Higher vanishing on complex units

Via an open cover, also recording MV finiteness. The H⁰ and H¹
computations are in `Point` and `Turn`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Betti

open Set Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {d : ℤ}

structure SmallMV (X : Type) [TopologicalSpace X] (d : ℤ) : Prop where
  mv : MVFinite X
  vanishing (A : Type) [AddCommGroup A] (i : ℤ) (h : d < i) : Subsingleton (cohom A X i)

namespace SmallMV

lemma mono (h : SmallMV X d) {d' : ℤ} (le : d ≤ d') : SmallMV X d' :=
  ⟨h.mv, fun A _ i hi => h.vanishing A i (le.trans_lt hi)⟩

lemma homotopyEquiv (h : SmallMV X d) (e : ContinuousMap.HomotopyEquiv X Y) :
    SmallMV Y d :=
  ⟨h.mv.homotopyEquiv e, fun A _ i hi =>
    have := h.vanishing A i hi
    (pull_qiso_equiv (A := A) e i).1.subsingleton⟩

lemma homeomorph (h : SmallMV X d) (e : X ≃ₜ Y) : SmallMV Y d :=
  h.homotopyEquiv e.toHomotopyEquiv

lemma contractible [ContractibleSpace X] : SmallMV X 0 :=
  ⟨.contractible, fun _ _ _ hi => cohom_subsingleton_contractible hi.ne'⟩

lemma empty [IsEmpty X] : SmallMV X d := by
  refine ⟨.empty, fun A _ i _ => Cx.exact_iff.mpr (fun x hx => ?_)⟩
  rw [Subsingleton.elim x 0]
  exact Cx.bdry_zero

lemma convex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (h : Convex ℝ s) : SmallMV s 0 := by
  rcases s.eq_empty_or_nonempty with rfl|hn
  · exact .empty
  · have := h.contractibleSpace hn
    exact .contractible

private lemma mid_subsingleton {G H K : Type} [AddCommGroup G] [AddCommGroup H]
    [AddCommGroup K] {f : G →+ H} {g : H →+ K} (e : Function.Exact f g)
    (hf : Subsingleton G) (hg : Subsingleton K) :
    Subsingleton H := by
  have hz (x : H) : x = 0 := by
    obtain ⟨y,rfl⟩ := (e x).mp (Subsingleton.elim ..)
    rw [hf.allEq y 0,map_zero]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

lemma cover {s t : Set X} (hs : IsOpen s) (ht : IsOpen t) (h : s ∪ t = univ)
    (ss : SmallMV s d) (st : SmallMV t d) (si : SmallMV ↑(s ∩ t) (d-1)) :
    SmallMV X d := by
  refine ⟨.cover hs ht h ss.mv st.mv si.mv, fun A _ i hi => ?_⟩
  refine mid_subsingleton ((Cx.fiber.les (pull A (Test.cmVal t))).mid i) ?_
    (st.vanishing A i hi)
  let k := ContinuousMap.inclusion (inter_subset_left (s := s) (t := t))
  have : Subsingleton (relCohom A k i) :=
    mid_subsingleton ((Cx.fiber.les (pull A k)).left (sub_add_cancel i 1))
      (si.vanishing A (i-1) (by omega)) (ss.vanishing A i hi)
  exact (relPull_inter (A := A) s t (by rwa [hs.interior_eq,ht.interior_eq]) i).1.subsingleton

lemma preimage {f : Y → X} (hf : IsEmbedding f) {s : Set X} (hs : s ⊆ range f)
    (h : SmallMV s d) : SmallMV ↑(f ⁻¹' s) d :=
  h.homeomorph (hf.homeomorphOfSubsetRange hs).symm

lemma sub_preimage {t s : Set X} (hst : s ⊆ t) (h : SmallMV s d) :
    SmallMV ↑((Subtype.val : t → X) ⁻¹' s) d :=
  h.preimage IsEmbedding.subtypeVal (by simpa using hst)

lemma union {s t : Set X} (hs : IsOpen s) (ht : IsOpen t)
    (ss : SmallMV s d) (st : SmallMV t d) (si : SmallMV ↑(s ∩ t) (d-1)) :
    SmallMV ↑(s ∪ t) d := by
  refine cover (hs.preimage continuous_subtype_val) (ht.preimage continuous_subtype_val)
    (by rw [← preimage_union]; ext x; exact iff_of_true x.property trivial)
    (ss.sub_preimage subset_union_left) (st.sub_preimage subset_union_right) ?_
  rw [← preimage_inter]
  exact si.sub_preimage (inter_subset_left.trans subset_union_left)

lemma slitPlane : SmallMV Complex.slitPlane 0 := by
  have := Complex.starConvex_one_slitPlane.contractibleSpace ⟨1, by simp⟩
  exact contractible

lemma complex_nonzero : SmallMV {z : ℂ // z ≠ 0} 1 := by
  change SmallMV ↥({z : ℂ | z ≠ 0}) _
  let s := Complex.slitPlane
  let t := Neg.neg ⁻¹' s
  have ht : SmallMV t 0 := slitPlane.preimage (Homeomorph.neg ℂ).isEmbedding
    (fun _ _ => (Homeomorph.neg ℂ).surjective _)
  rw [show {z : ℂ | z ≠ 0} = s ∪ t by
    ext z
    constructor
    · exact Complex.mem_slitPlane_or_neg_mem_slitPlane
    · rintro (h|h)
      · exact Complex.slitPlane_ne_zero h
      · exact neg_ne_zero.mp (Complex.slitPlane_ne_zero h)]
  refine union Complex.isOpen_slitPlane (Complex.isOpen_slitPlane.preimage continuous_neg)
    (slitPlane.mono (by decide)) (ht.mono (by decide)) ?_
  rw [show s ∩ t = {z | 0 < z.im} ∪ {z | z.im < 0} by
    ext z
    simp [t,s, Complex.mem_slitPlane_iff]
    grind]
  have h : IsLinearMap ℝ Complex.im := Complex.imCLM.toLinearMap.isLinear
  rw [sub_self]
  refine union (isOpen_lt continuous_const Complex.continuous_im)
    (isOpen_lt Complex.continuous_im continuous_const)
    (convex (convex_halfSpace_gt h 0)) (convex (convex_halfSpace_lt h 0)) ?_
  rw [show ({z : ℂ | 0 < z.im} ∩ {z | z.im < 0}) = ∅ from
    eq_empty_of_forall_notMem (fun z h => lt_asymm (show 0 < z.im from h.1) h.2)]
  exact empty

lemma complex_units : SmallMV ℂˣ 1 :=
  complex_nonzero.homeomorph unitsHomeomorphNeZero.symm

end SmallMV

lemma cohom_subsingleton_neg {A : Type} [AddCommGroup A] {i : ℤ} (h : i < 0) :
    Subsingleton (cohom A X i) := by
  rw [Cx.exact_iff]
  intro x hx
  rw [(isGE i h).allEq x 0]
  exact Cx.bdry_zero

lemma cohom_subsingleton_units {A : Type} [AddCommGroup A] {i : ℤ}
    (h : i ≠ 0) (h' : i ≠ 1) :
    Subsingleton (cohom A ℂˣ i) := by
  rcases lt_or_ge i 0 with h|_
  · exact cohom_subsingleton_neg h
  · exact SmallMV.complex_units.vanishing A i (by omega)

lemma MVFinite.complex_units : MVFinite ℂˣ := SmallMV.complex_units.mv

end OAI.NumberTheory.Transcendence.Betti

end
end
end
