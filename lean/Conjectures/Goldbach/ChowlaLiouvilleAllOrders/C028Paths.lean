import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C008PrimeTwist
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C011Law

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Paths.Stable
/-! # Adaptive iteration through an arbitrary finite number of lifts -/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} [Fintype α] [DecidableEq α]
  {w C ε t d b B E e σ β : ℝ} {T G H : α → α → ℝ}
  {U W R : Finset α} {V : ℕ → Finset α}

/-- Stability data on the original restricted kernel. The width b is
fixed once for all stages. B is the total permitted outer loss. -/
structure Stable (w C ε t d b B σ β : ℝ) (T : α → α → ℝ)
    (U W : Finset α) (V : ℕ → Finset α) : Prop where
  design : Design w T U W V t d σ (3 * β / 4)
  majorant : Majorant w C ε T
  budget : Budget w C ε d b B
  loss : 16 * (B + 2 * b) ≤ β

namespace Stable

variable (h : Stable w C ε t d b B σ β T U W V)

include h

theorem alive (st : State w d b E T G R) (he : E ≤ B) :
    Design w G (U \ R) (W \ R) (fun i => V i \ R) (t / 2) (d / 2) σ (β / 2) :=
  h.design.survive st
    (by linarith [h.budget.small h.majorant.Cpos, h.budget.bpos, h.design.small])
    (by linarith [h.loss])

theorem advance (st : State w d b E T G R) (hh : Bounds w H) (hle : ∀ x y, H x y ≤ G x y)
    (hc : edges w G univ univ - edges w H univ univ ≤ e) (he : E + e ≤ B) :
    ∃ S : Finset α, R ⊆ S ∧ State w d b (E + e) T (survivors H S) S ∧
      d * mass w S ≤ 8 * (E + e) ∧
      Design w (survivors H S) (U \ S) (W \ S) (fun i => V i \ S)
        (t / 2) (d / 2) σ (β / 2) := by
  obtain ⟨S,hS,hst⟩ := st.update h.design.bounds h.majorant hh hle hc (h.budget.tight he)
  exact ⟨S,hS,hst,hst.sharp,h.alive hst he⟩

/-- The predicate P can carry the frequencies or central comparisons through
the iteration. At a given stage they need only be preserved after arbitrary
further restrictions to subsets of vertices. -/
theorem iterate (P : ℕ → (α → α → ℝ) → Finset α → Prop)
    (h₀ : P 0 T ∅) (n : ℕ) (he : 0 ≤ e) (hn : n * e ≤ B)
    (lift : ∀ j < n, ∀ G R, P j G R →
      Design w G (U \ R) (W \ R) (fun i => V i \ R) (t / 2) (d / 2) σ (β / 2) →
      ∃ H, Bounds w H ∧ (∀ x y, H x y ≤ G x y) ∧
        edges w G univ univ - edges w H univ univ ≤ e ∧
        ∀ S, R ⊆ S → P (j+1) (survivors H S) S) :
    ∃ G R, P n G R ∧ State w d b (n * e) T G R ∧ d * mass w R ≤ 8 * (n * e) ∧
      Design w G (U \ R) (W \ R) (fun i => V i \ R) (t / 2) (d / 2) σ (β / 2) := by
  have cap (j : ℕ) (hj : j ≤ n) : j * e ≤ B :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) he).trans hn
  have aux (j : ℕ) (hj : j ≤ n) : ∃ G R, P j G R ∧ State w d b (j * e) T G R := by
    induction j with
    | zero =>
      refine ⟨T, ∅, h₀, ?_⟩
      simpa using (State.initial h.design.bounds h.budget.dpos.le h.budget.bpos)
    | succ i ih =>
      have hi : i ≤ n := Nat.le_of_succ_le hj
      obtain ⟨G,R,hp,st⟩ := ih hi
      obtain ⟨H,hh,hle,hc,hl⟩ := lift i hj G R hp (h.alive st (cap i hi))
      have hc' := cap (i+1) hj
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hc' ⊢
      obtain ⟨S,hrs,st',_,_⟩ := h.advance st hh hle hc hc'
      exact ⟨_, S, hl S hrs, st'⟩
  obtain ⟨G,R,hp,st⟩ := aux n le_rfl
  exact ⟨G,R,hp,st,st.sharp,h.alive st hn⟩

end Stable
end Chowla.Paths
end
end

-- Chowla.Paths.Eigen
/-! # A normalized eigenbasis for finite kernels -/

noncomputable section
noncomputable section

open Finset Matrix
namespace Chowla.Paths

variable {α : Type*} [Fintype α] [DecidableEq α] {w : ℝ} {T : α → α → ℝ}

omit [DecidableEq α] in
theorem basis_scale {f g : α → ℝ} (hw : 0 < w) :
    w * (∑ x, f x / Real.sqrt w * (g x / Real.sqrt w)) = ∑ x, f x * g x := by
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  rw [div_mul_div_comm, ← sq, Real.sq_sqrt hw.le, mul_div_cancel₀ _ hw.ne']

set_option maxRecDepth 4096 in
/-- Rescale the columns of the orthogonal matrix of the real symmetric
matrix with entries wT(x,y). -/
def frameOfSymmetric (hw : 0 < w) (hs : ∀ x y, T x y = T y x) : Frame w T := by
  let A : Matrix α α ℝ := Matrix.of (fun x y => w * T x y)
  have hA : A.IsHermitian := by
    apply Matrix.ext
    intro x y
    simp [A, hs y x]
  let U := hA.eigenvectorUnitary
  let u : α → α → ℝ := fun i x => (U : Matrix α α ℝ) x i
  refine ⟨fun i x => u i x / Real.sqrt w, hA.eigenvalues, ?_, ?_, ?_⟩
  · intro i j
    unfold dot avg
    rw [basis_scale hw]
    have h := congrArg (fun A : Matrix α α ℝ => A i j) (Unitary.coe_star_mul_self U)
    simpa only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply] using h
  · intro i j
    rw [basis_scale hw (f := fun k => u k i) (g := fun k => u k j)]
    have h := congrArg (fun A : Matrix α α ℝ => A i j) (Unitary.coe_mul_star_self U)
    change ((U : Matrix α α ℝ) * star (U : Matrix α α ℝ)) i j = (1 : Matrix α α ℝ) i j at h
    simpa only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply] using h
  · intro i x
    have he : (∑ y, w * T x y * u i y) = hA.eigenvalues i * u i x :=
      congrFun (hA.mulVec_eigenvectorBasis i) x
    unfold step avg
    simp only [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum, ← mul_assoc, he]

end Chowla.Paths
end
end

-- Chowla.Paths.Detect
/-! # Detection of four-step paths by the normalized square of a truncated kernel -/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Paths.Frame

variable {α : Type*} [Fintype α] [DecidableEq α] {w r C ε h κ L : ℝ}
  {T : α → α → ℝ} (F : Frame w T)

/-- This normalization avoids a bound on the largest diagonal entry. -/
def ratio (r : ℝ) (x y : α) : ℝ :=
  F.K r x y ^ 2 / (F.a r x * F.a r y)

theorem ratio_nn (r : ℝ) (x y : α) : 0 ≤ F.ratio r x y :=
  div_nonneg (sq_nonneg _) (mul_nonneg (F.a_pos _ _).le (F.a_pos _ _).le)

theorem ratio_le (r : ℝ) (x y : α) : F.ratio r x y ≤ 1 :=
  (div_le_one (mul_pos (F.a_pos _ _) (F.a_pos _ _))).mpr (F.K_sq _ _ _)

theorem ratio_symm (r : ℝ) (x y : α) : F.ratio r x y = F.ratio r y x := by
  rw [ratio, ratio, F.K_symm r x y, mul_comm (F.a r x)]

def threshold (r h : ℝ) (A : Finset α) (x y : α) : ℝ :=
  if x ∈ A ∧ y ∈ A ∧ h ≤ F.ratio r x y then 1 else 0

theorem relation (r h : ℝ) (A : Finset α) : Relation (F.threshold r h A) A where
  symm x y := by
    simp only [threshold, F.ratio_symm r x y, and_left_comm]
  bits x y := by unfold threshold; split <;> simp
  support x y hxy := by
    unfold threshold at hxy
    split at hxy
    · exact (by assumption : x ∈ A ∧ y ∈ A ∧ h ≤ F.ratio r x y).1
    · simp at hxy

theorem detects (ht : Bounds w T) (r h : ℝ) (A : Finset α) :
    Detects w T (F.threshold r h A) h (r ^ 2 * F.energy r) := by
  intro s t
  have hd (x y : α) : h * F.threshold r h A x y ≤ F.ratio r x y := by
    unfold threshold
    split
    · rename_i hi
      simpa using hi.2.2
    · simpa using F.ratio_nn r x y
  have hr (x y : α) : F.ratio r x y ≤ two w T x y +
      (F.K r x y - two w T x y) * (F.K r x y / (F.a r x * F.a r y)) := by
    have hl : F.K r x y / (F.a r x * F.a r y) ≤ 1 :=
      (div_le_one (mul_pos (F.a_pos r x) (F.a_pos r y))).mpr (F.K_le r x y)
    have hc := mul_le_of_le_one_right (ht.two.nonneg x y) hl
    rw [ratio, sq, mul_div_assoc, sub_mul]
    linarith
  change h * total w (F.threshold r h A) s t ≤ total w (two w T) s t + _
  rw [← mul_total]
  refine le_trans ?_ (add_le_add le_rfl (F.tail_weighted ht.hw r s t))
  rw [← total_add]
  exact edges_le ht.hw fun x _ y _ => (hd x y).trans (hr x y)

theorem ratio_cauchy (hw : 0 ≤ w) (r : ℝ) (A : Finset α) :
    edges w (F.K r) A A ^ 2 ≤ edges w (F.ratio r) A A * (avg w A (F.a r)) ^ 2 := by
  rw [sq (avg _ _ _), ← total_prod]
  apply total_cauchy hw
  · exact fun _ _ _ _ => F.ratio_nn _ _ _
  · exact fun _ _ _ _ => (mul_pos (F.a_pos _ _) (F.a_pos _ _)).le
  · intro x _ y _
    rw [ratio, div_mul_cancel₀ _ (mul_pos (F.a_pos r x) (F.a_pos r y)).ne']

theorem ratio_threshold (hw : 0 ≤ w) (hm : mass w (univ : Finset α) ≤ 2)
    (r : ℝ) (hh : 0 ≤ h) (A : Finset α) :
    edges w (F.ratio r) A A ≤ edges w (F.threshold r h A) univ univ + 4 * h := by
  have h1 : total w (F.ratio r) A A ≤
      total w (fun x y => F.threshold r h A x y + h) A A := by
    apply edges_le hw
    intro x hx y hy
    unfold threshold
    split
    · exact (F.ratio_le r x y).trans (le_add_of_nonneg_right hh)
    · rename_i hn
      have hh' : ¬ h ≤ F.ratio r x y := fun hh' => hn ⟨hx, hy, hh'⟩
      simpa using (lt_of_not_ge hh').le
  rw [total_add w A A _ (fun _ _ => h), total_const] at h1
  refine h1.trans (add_le_add ?_ ?_)
  · have hd := F.relation r h A
    exact (avg_mono hw (subset_univ A) fun _ _ => hd.deg_nn hw _ A).trans
      (avg_le hw fun x _ => avg_mono hw (subset_univ A) fun _ _ => hd.nonneg _ _)
  · have hA := (mass_mono hw (subset_univ A)).trans hm
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [mass_nonneg hw A]) hh

theorem threshold_dense (hw : 0 ≤ w) (hm : mass w (univ : Finset α) ≤ 2)
    (hc : 1 ≤ C) (hh : 0 ≤ h) (hE : F.energy r ≤ 4 * C) (A : Finset α)
    (hl : 0 ≤ L) (hL : L ≤ edges w (two w T) A A - r ^ 2 * mass w A)
    (hk : (4 * κ + 4 * h) * (2 + 4 * C) ^ 2 ≤ L ^ 2) :
    4 * κ ≤ edges w (F.threshold r h A) univ univ := by
  have hc' := hL.trans (F.K_mass r A)
  have hl' := (pow_le_pow_left₀ hl hc' 2).trans (F.ratio_cauchy hw r A)
  have ha : avg w A (F.a r) ≤ 2 + 4 * C := by
    refine (avg_mono hw (subset_univ A) (fun x _ => (F.a_pos r x).le)).trans ?_
    rw [F.mean_a]
    exact add_le_add hm hE
  have hb := pow_le_pow_left₀ (avg_nonneg hw fun x _ => (F.a_pos r x).le) ha 2
  have hd := mul_le_mul (F.ratio_threshold hw hm r hh A) hb (sq_nonneg _)
    ((total_nonneg (T := F.ratio r) (s := A) (t := A) hw fun _ _ _ _ => F.ratio_nn _ _ _).trans
      (F.ratio_threshold hw hm r hh A))
  have hf := le_of_mul_le_mul_right ((hk.trans hl').trans hd)
    (sq_pos_of_pos (by linarith : 0 < 2 + 4 * C))
  linarith

include F in
/-- The spectral estimate and the column argument combined, including explicit
numerical requirements on the comparison and rectangle errors. -/
theorem paths (ht : Bounds w T) (hcomp : Majorant w C ε T)
    (hm : mass w (univ : Finset α) ≤ 2) (A : Finset α)
    (hr : 0 < r) (he : 2 * ε ≤ r ^ 2) (he' : 8 * C * ε ≤ r ^ 4)
    (hl : 0 ≤ L) (hL : L ≤ edges w (two w T) A A - r ^ 2 * mass w A)
    (hk : 0 < κ) (hh : 0 ≤ h)
    (hd : (4 * κ + 4 * h) * (2 + 4 * C) ^ 2 ≤ L ^ 2)
    {σ v : ℝ} (hs : 0 < σ) (hv : 0 ≤ v) (hvs : 100 * v ≤ κ * σ ^ 2)
    (he'' : 64 * C * r ^ 2 ≤ h * v * σ ^ 2) :
    ∃ U ⊆ A, κ ≤ mass w U ∧ PathBound w T U σ ((h * v * σ ^ 2 / 8) ^ 2 / 2) := by
  have hE := F.energy_le ht hcomp hm hr he he'
  have he3 : 16 * (r ^ 2 * F.energy r) ≤ h * v * σ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hE (sq_nonneg r)]
  exact four_step_of_detects ht hm (F.relation r h A) (F.detects ht r h A)
    (F.threshold_dense ht.hw hm hcomp.Cpos hh hE A hl hL hd) hk hs hv hh hvs he3

end Chowla.Paths.Frame
end
end

-- Chowla.Paths.Four
/-! # The four-step path lemma for the original graph

The retained high-degree set is used as the set of permitted endpoints.
Intermediate vertices can run over the original graph, since the later
layer restriction controls exactly the paths that leave the selected layers.
-/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} [Fintype α] {T : α → α → ℝ} {w d C ε r κ σ v h : ℝ}

theorem edges_two_rect (h : Bounds w T) (s t : Finset α) :
    edges w (two w T) s t = avg w univ (fun z => deg w T z s * deg w T z t) := by
  unfold edges
  simp_rw [deg_two h]
  unfold step
  rw [avg_comm w s univ (fun x z => T x z * deg w T z t)]
  exact avg_congr fun z _ => (avg_congr fun x _ =>
    congrArg (· * deg w T z t) (h.symm x z)).trans (avg_mul _ _ _ _)

theorem two_mass_lower (ht : Bounds w T) (hm : 0 < mass w (univ : Finset α))
    {A : Finset α} (hd : 0 ≤ d)
    (he : 2 * d * mass w (univ : Finset α) ≤ edges w T A A) :
    4 * d ^ 2 * mass w (univ : Finset α) ≤ edges w (two w T) A A := by
  have he' := he.trans (ht.edges_mono (subset_univ A) (Subset.refl _))
  have hs := pow_le_pow_left₀ (mul_nonneg (by positivity) hm.le) he' 2
  have hc := hs.trans (avg_sq_le w univ (fun x => deg w T x A))
  rw [edges_two_rect ht]
  simp only [sq] at hc
  exact le_of_mul_le_mul_left (by linarith) hm

theorem dense_endpoint (ht : Bounds w T) (hw : 0 < w) (hcomp : Majorant w C ε T)
    (hm : 0 < mass w (univ : Finset α)) (hd : 0 < d) (he : ε ≤ d)
    (hr : r ^ 2 ≤ d ^ 2)
    (hdens : 8 * d * mass w (univ : Finset α) ≤ edges w T univ univ) :
    ∃ A : Finset α, d ^ 3 / C ≤ edges w (two w T) A A - r ^ 2 * mass w A ∧
      ∀ x ∈ A, d ≤ deg w T x A := by
  obtain ⟨A, _, hA, hdeg⟩ := prune ht hw hd.le univ
  have hm' : d ≤ C * mass w (univ : Finset α) := by
    apply le_of_mul_le_mul_right _ hm
    linarith [hcomp.square ht.hw univ, mul_le_mul_of_nonneg_right he hm.le, mul_pos hd hm]
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one hcomp.Cpos
  have hl : d ^ 3 / C ≤ d ^ 2 * mass w (univ : Finset α) := by
    rw [div_le_iff₀ hC]
    linarith [mul_le_mul_of_nonneg_left hm' (sq_nonneg d)]
  have hl' := two_mass_lower (A := A) ht hm hd.le (by linarith [mul_pos hd hm])
  refine ⟨A, ?_, hdeg⟩
  have hr' := mul_le_mul hr (mass_mono ht.hw (subset_univ A)) (mass_nonneg ht.hw _) (sq_nonneg _)
  linarith [mul_nonneg (sq_nonneg d) hm.le]

/-- Explicit forms of the two thresholds in the path lemma. The first is
independent of the test-set threshold σ. -/
def kappa (C d : ℝ) := (d ^ 3 / C) ^ 2 / (8 * (2 + 4 * C) ^ 2)

def pairThreshold (κ σ : ℝ) := κ * σ ^ 2 / 100

def pathThreshold (κ σ : ℝ) := (κ * pairThreshold κ σ * σ ^ 2 / 8) ^ 2 / 2

theorem kappa_pos (hc : 0 < C) (hd : 0 < d) : 0 < kappa C d := by
  unfold kappa; positivity

theorem pairThreshold_pos (hk : 0 < κ) (hs : 0 < σ) : 0 < pairThreshold κ σ := by
  unfold pairThreshold; positivity

theorem pathThreshold_pos (hk : 0 < κ) (hs : 0 < σ) : 0 < pathThreshold κ σ := by
  unfold pathThreshold
  have := pairThreshold_pos hk hs
  positivity

theorem kappa_eq (hc : 0 < C) (d : ℝ) :
    (4 * kappa C d + 4 * kappa C d) * (2 + 4 * C) ^ 2 = (d ^ 3 / C) ^ 2 := by
  unfold kappa
  have hp : 8 * (2 + 4 * C) ^ 2 ≠ 0 := by positivity
  linarith [div_mul_cancel₀ ((d ^ 3 / C) ^ 2) hp]

/-- A.25. Every vertex of the returned set also has degree at least d.
Taking d = δ/8 gives the density normalization of the manuscript. -/
theorem four_step (ht : Bounds w T) (hw : 0 < w) (hcomp : Majorant w C ε T)
    (hm0 : 0 < mass w (univ : Finset α)) (hm : mass w (univ : Finset α) ≤ 2)
    (hd : 0 < d) (hdens : 8 * d * mass w (univ : Finset α) ≤ edges w T univ univ)
    (hr : 0 < r) (hrd : r ^ 2 ≤ d ^ 2) (he : ε ≤ d)
    (he₁ : 2 * ε ≤ r ^ 2) (he₂ : 8 * C * ε ≤ r ^ 4) (hs : 0 < σ)
    (he₃ : 64 * C * r ^ 2 ≤ kappa C d * pairThreshold (kappa C d) σ * σ ^ 2) :
    ∃ U : Finset α, kappa C d ≤ mass w U ∧ (∀ x ∈ U, d ≤ deg w T x univ) ∧
      PathBound w T U σ (pathThreshold (kappa C d) σ) := by
  classical
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one hcomp.Cpos
  have hk := kappa_pos hc hd
  obtain ⟨A, hA, hdeg⟩ := dense_endpoint ht hw hcomp hm0 hd he hrd hdens
  let F := frameOfSymmetric hw ht.symm
  have hvs : 100 * pairThreshold (kappa C d) σ ≤ kappa C d * σ ^ 2 := by
    unfold pairThreshold; linarith
  obtain ⟨U,hU,hU',hp⟩ := F.paths ht hcomp hm A hr he₁ he₂ (by positivity) hA
    hk hk.le (kappa_eq hc d).le hs (pairThreshold_pos hk hs).le hvs he₃
  exact ⟨U, hU', fun x hx => (hdeg x (hU hx)).trans (ht.deg_mono x (subset_univ A)), hp⟩

end Chowla.Paths
end
end

-- Chowla.Paths.Prepare
/-! # Finite construction of the subgraph for polynomial and central lifting -/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Paths

/-- The pruning threshold between the two distinguished sides. -/
def side (C d : ℝ) := d * kappa C d / 100

/-- Normalized four-step path bound. -/
def beta (C d σ : ℝ) := pathThreshold (kappa C d) σ

/-- The threshold for each successive layer. -/
def floorDeg (C d σ : ℝ) := min (side C d) (beta C d σ / 1000)

/-- The upper endpoint of the small region in the initial segment argument. -/
def width (C d σ : ℝ) := floorDeg C d σ / (8 * C)

/-- Numerical input to the finite construction. -/
structure Admissible (w C ε d σ r B : ℝ) : Prop where
  dpos : 0 < d
  sigpos : 0 < σ
  rpos : 0 < r
  small : r ^ 2 ≤ d ^ 2
  base : ε ≤ d
  noise : 2 * ε ≤ r ^ 2
  trace : 8 * C * ε ≤ r ^ 4
  cutError : 64 * C * r ^ 2 ≤ kappa C d * pairThreshold (kappa C d) σ * σ ^ 2
  atom : w ≤ width C d σ
  pruneNoise : 8 * ε ≤ floorDeg C d σ
  cap : 8 * B ≤ floorDeg C d σ * width C d σ
  loss : B ≤ floorDeg C d σ

variable {w C ε d σ r B : ℝ}

theorem side_pos (hc : 0 < C) (hd : 0 < d) : 0 < side C d :=
  div_pos (mul_pos hd (kappa_pos hc hd)) (by norm_num)

theorem beta_pos (hc : 0 < C) (hd : 0 < d) (hs : 0 < σ) : 0 < beta C d σ :=
  pathThreshold_pos (kappa_pos hc hd) hs

theorem floorDeg_pos (hc : 0 < C) (hd : 0 < d) (hs : 0 < σ) :
    0 < floorDeg C d σ :=
  lt_min (side_pos hc hd) (div_pos (beta_pos hc hd hs) (by norm_num))

theorem width_mul (hc : 0 < C) (d σ : ℝ) : 8 * C * width C d σ = floorDeg C d σ := by
  exact mul_div_cancel₀ _ (by positivity : 8 * C ≠ 0)

theorem floorDeg_beta (C d σ : ℝ) : 1000 * floorDeg C d σ ≤ beta C d σ := by
  have h : floorDeg C d σ ≤ beta C d σ / 1000 := min_le_right _ _
  linarith

theorem Admissible.budget (h : Admissible w C ε d σ r B) (hc : 0 < C) :
    Budget w C ε (floorDeg C d σ) (width C d σ) B := by
  have hd := floorDeg_pos hc h.dpos h.sigpos
  have hw : 0 < width C d σ := div_pos hd (by positivity)
  exact ⟨hd, hw.le, h.atom, (width_mul hc d σ).le, h.pruneNoise, h.cap⟩

/-- A.25–A.26. Build all distinguished sets and the fixed induced graph
before any outer deletions. Stable.iterate accepts adaptive choices of
the subsequent subgraphs, with the single total budget B. -/
theorem prepare {α : Type*} [Fintype α] [DecidableEq α] {T : α → α → ℝ}
    (ht : Bounds w T) (hw : 0 < w) (hcomp : Majorant w C ε T)
    (hm0 : 0 < mass w (univ : Finset α)) (hm : mass w (univ : Finset α) ≤ 2)
    (hdens : 8 * d * mass w (univ : Finset α) ≤ edges w T univ univ)
    (hs : Admissible w C ε d σ r B) :
    ∃ U W : Finset α, let V := layer w T (floorDeg C d σ) (U ∪ W)
      Stable w C ε (side C d) (floorDeg C d σ) (width C d σ) B σ (beta C d σ)
        (cut T (V 4)) U W V := by
  obtain ⟨A,ha,hdeg,hpaths⟩ := four_step ht hw hcomp hm0 hm hs.dpos hdens
    hs.rpos hs.small hs.base hs.noise hs.trace hs.sigpos hs.cutError
  have hc : 0 < C := zero_lt_one.trans_le hcomp.Cpos
  have ht0 := side_pos hc hs.dpos
  have hsmall : 5 * side C d ≤ d * kappa C d := by unfold side at ht0 ⊢; linarith
  obtain ⟨U,hU,W,_,hu,hw',huw,hwu⟩ := bipartite ht hw hm hs.dpos.le ht0.le ha hdeg hsmall
  have hp : PathBound w T U σ (beta C d σ) :=
    fun s hs' t ht' => hpaths s (hs'.trans hU) t (ht'.trans hU)
  have hb := hs.budget hc
  have hdb : 32 * floorDeg C d σ ≤ beta C d σ := by
    linarith [floorDeg_beta C d σ,hb.dpos]
  have hdt : floorDeg C d σ ≤ side C d := min_le_left _ _
  refine ⟨U, W, build_design ht hm hb.dpos hdt hdb hu hw' huw hwu hp,
    hcomp.mono (cut_le ht _), hb, ?_⟩
  linarith [hb.small hcomp.Cpos, hb.dpos, hs.loss, floorDeg_beta C d σ]

end Chowla.Paths
end
end

-- Chowla.Paths.Powers
/-! # Polynomial dependence on the input density

For a cutoff σ ≥ A dᵏ the graph gives a path lower bound of order
d^(24 + 8k), and the common error budget may be taken of order
d^(48 + 16k). Constants here are independent of d, σ and the graph.
-/

noncomputable section
noncomputable section
namespace Chowla.Paths

/-- The density and lower bound on the two test-set masses. -/
structure Range (A : ℝ) (k : ℕ) (d σ : ℝ) : Prop where
  dpos : 0 < d
  dle : d ≤ 1
  sig : A * d ^ k ≤ σ

/-- A uniform lower bound, indexed by its exponent in d. -/
def PowerBound (A : ℝ) (k n : ℕ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ d σ, Range A k d σ → a * d ^ n ≤ f d σ

namespace PowerBound

variable {A : ℝ} {k m n : ℕ} {f g : ℝ → ℝ → ℝ}

theorem nonneg (h : PowerBound A k n f) {d σ : ℝ} (hR : Range A k d σ) :
    0 ≤ f d σ := by
  obtain ⟨a,ha,h⟩ := h
  exact (mul_nonneg ha.le (pow_nonneg hR.dpos.le _)).trans (h _ _ hR)

theorem base (A : ℝ) (k : ℕ) : PowerBound A k 1 (fun d _ => d) :=
  ⟨1, zero_lt_one, fun d _ _ => by simp⟩

theorem sigma (hA : 0 < A) (k : ℕ) : PowerBound A k k (fun _ σ => σ) :=
  ⟨A,hA,fun _ _ hR => hR.sig⟩

theorem weaken {m : ℕ} (h : PowerBound A k n f) (hn : n ≤ m) :
    PowerBound A k m f := by
  obtain ⟨a,ha,h⟩ := h
  refine ⟨a,ha,?_⟩
  intro d σ hR
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hR.dpos.le hR.dle hn) ha.le).trans
    (h d σ hR)

theorem mul (hf : PowerBound A k m f) (hg : PowerBound A k n g) :
    PowerBound A k (m + n) (fun d σ => f d σ * g d σ) := by
  obtain ⟨a,ha,h₁⟩ := hf
  obtain ⟨b,hb,h₂⟩ := hg
  refine ⟨a*b,mul_pos ha hb,?_⟩
  intro d σ hR
  rw [pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h₁ d σ hR) (h₂ d σ hR) (mul_nonneg hb.le (pow_nonneg hR.dpos.le n))
    ((mul_nonneg ha.le (pow_nonneg hR.dpos.le m)).trans (h₁ d σ hR))

theorem pow (hf : PowerBound A k m f) (n : ℕ) :
    PowerBound A k (m * n) (fun d σ => f d σ ^ n) := by
  obtain ⟨a,ha,h⟩ := hf
  refine ⟨a ^ n,pow_pos ha n,?_⟩
  intro d σ hR
  rw [pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg ha.le (pow_nonneg hR.dpos.le _)) (h d σ hR) _

theorem div (hf : PowerBound A k m f) {b : ℝ} (hb : 0 < b) :
    PowerBound A k m (fun d σ => f d σ / b) := by
  obtain ⟨a,ha,h⟩ := hf
  refine ⟨a / b,div_pos ha hb,?_⟩
  intro d σ hR
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (h d σ hR) hb.le

theorem min (hf : PowerBound A k n f) (hg : PowerBound A k n g) :
    PowerBound A k n (fun d σ => Min.min (f d σ) (g d σ)) := by
  obtain ⟨a,ha,h₁⟩ := hf
  obtain ⟨b,hb,h₂⟩ := hg
  refine ⟨Min.min a b,lt_min ha hb,?_⟩
  intro d σ hR
  have hp := pow_nonneg hR.dpos.le n
  exact le_min ((mul_le_mul_of_nonneg_right (min_le_left a b) hp).trans (h₁ d σ hR))
    ((mul_le_mul_of_nonneg_right (min_le_right a b) hp).trans (h₂ d σ hR))

theorem cast (hf : PowerBound A k m f) (he : m = n) : PowerBound A k n f := he ▸ hf

end PowerBound

variable {A C : ℝ} {k : ℕ}

theorem bound_kappa (A : ℝ) (k : ℕ) (hc : 0 < C) :
    PowerBound A k 6 (fun d _ => kappa C d) :=
  ((((PowerBound.base A k).pow 3).div hc).pow 2).div
    (show 0 < 8 * (2 + 4 * C) ^ 2 by positivity)

theorem bound_side (A : ℝ) (k : ℕ) (hc : 0 < C) :
    PowerBound A k 7 (fun d _ => side C d) :=
  ((PowerBound.base A k).mul (bound_kappa A k hc)).div (show (0:ℝ) < 100 by norm_num)

def reachScale (C d σ : ℝ) := kappa C d * pairThreshold (kappa C d) σ * σ ^ 2

theorem bound_reach (hA : 0 < A) (k : ℕ) (hc : 0 < C) :
    PowerBound A k (12 + 4*k) (reachScale C) := by
  have hk := bound_kappa A k hc
  have hs := (PowerBound.sigma hA k).pow 2
  exact ((hk.mul ((hk.mul hs).div (show (0:ℝ) < 100 by norm_num))).mul hs).cast (by ring)

theorem bound_beta (hA : 0 < A) (k : ℕ) (hc : 0 < C) :
    PowerBound A k (24 + 8*k) (beta C) :=
  ((((bound_reach hA k hc).div (show (0:ℝ) < 8 by norm_num)).pow 2).div
    (show (0:ℝ) < 2 by norm_num)).cast (by ring)

theorem bound_floorDeg (hA : 0 < A) (k : ℕ) (hc : 0 < C) :
    PowerBound A k (24 + 8*k) (floorDeg C) :=
  ((bound_side A k hc).weaken (show 7 ≤ 24 + 8*k by omega)).min
    ((bound_beta hA k hc).div (show (0:ℝ) < 1000 by norm_num))

theorem bound_width (hA : 0 < A) (k : ℕ) (hc : 0 < C) :
    PowerBound A k (24 + 8*k) (width C) :=
  (bound_floorDeg hA k hc).div (show 0 < 8 * C by positivity)

/-- A simultaneous lower bound for every density-dependent budget. -/
def capacity (C d σ : ℝ) :=
  min (d ^ 2)
    (min (reachScale C d σ / (64*C))
      (min (width C d σ)
        (min (floorDeg C d σ / 8) (floorDeg C d σ * width C d σ / 8))))

theorem bound_capacity (hA : 0 < A) (k : ℕ) (hc : 0 < C) :
    PowerBound A k (48 + 16*k) (capacity C) := by
  have hf := bound_floorDeg hA k hc
  have hw := bound_width hA k hc
  have h₈ : (0:ℝ) < 8 := by norm_num
  have hd := ((PowerBound.base A k).pow 2).weaken (show 1 * 2 ≤ 48 + 16*k by omega)
  have hr := ((bound_reach hA k hc).div (show 0 < 64*C by positivity)).weaken
    (show 12 + 4*k ≤ 48 + 16*k by omega)
  have hn : 24 + 8*k ≤ 48 + 16*k := by omega
  have he := (((hf.mul hw).div h₈).cast
    (show (24 + 8*k) + (24 + 8*k) = 48 + 16*k by ring))
  exact hd.min (hr.min ((hw.weaken hn).min (((hf.div h₈).weaken hn).min he)))

end Chowla.Paths
end
end

-- Chowla.Paths.Scale
/-! # Uniform numerical choices for both applications of the path lemma -/

noncomputable section
noncomputable section
open Filter
namespace Chowla.Paths

variable {A C N w d σ r ε B a γ : ℝ} {m k : ℕ}

/-- A fixed power gap absorbs every fixed constant. -/
theorem absorb {p q : ℝ} (hpq : p < q) (a : ℝ) :
    ∀ᶠ N : ℝ in atTop, a * N ^ p ≤ N ^ q := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_rpow_atTop (sub_pos.mpr hpq)).eventually (eventually_ge_atTop a)] with N hN h
  change a ≤ N ^ (q-p) at h
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ N ^ p)).trans ?_
  rw [← Real.rpow_add hN, sub_add_cancel]

/-- Uniformity in d and σ, including parameters that depend on N. -/
theorem PowerBound.absorb {f : ℝ → ℝ → ℝ} (h : PowerBound A k m f)
    (hg : a * m < γ) :
    ∀ᶠ N : ℝ in atTop, ∀ d σ, Range A k d σ → N ^ (-a) ≤ 8*d → N ^ (-γ) ≤ f d σ := by
  obtain ⟨b,hb,hf⟩ := h
  have he : -γ < -a * (m:ℝ) := by linarith
  filter_upwards [eventually_gt_atTop 0,
    Chowla.Paths.absorb he ((8:ℝ)^m / b)] with N hN h
  intro d σ hR hd
  rw [Real.rpow_mul_natCast hN.le] at h
  have hh := h.trans (pow_le_pow_left₀ (by positivity : 0 ≤ N ^ (-a)) hd m)
  rw [div_mul_eq_mul_div, div_le_iff₀ hb, mul_pow] at hh
  refine le_trans ?_ (hf _ _ hR)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (8:ℝ) ^ m)
  linarith

theorem admissible_of_capacity (hc : 0 < C) (hA : 0 < A) (hR : Range A k d σ)
    (hr : 0 < r) (hε : 0 ≤ ε) (he : 2 * ε ≤ r ^ 2) (he' : 8 * C * ε ≤ r ^ 4)
    (hw : w ≤ B) (hb : r ^ 2 ≤ B) (hcap : B ≤ capacity C d σ) :
    Admissible w C ε d σ r B := by
  simp only [capacity, le_min_iff] at hcap
  obtain ⟨h1,h2,h3,h4,h5⟩ := hcap
  have hh : 0 < σ := (mul_pos hA (pow_pos hR.dpos k)).trans_le hR.sig
  have hd : d ^ 2 ≤ d := by nlinarith [hR.dle, hR.dpos]
  have h6 := (le_div_iff₀ (show 0 < 64 * C by positivity)).mp h2
  have h7 := (le_div_iff₀ (by norm_num : (0:ℝ) < 8)).mp h5
  have h8 := mul_le_mul_of_nonneg_left hb (show 0 ≤ 64 * C by positivity)
  refine ⟨hR.dpos, hh, hr, hb.trans h1, ?_, he, he', ?_, hw.trans h3, ?_, ?_, ?_⟩
  · linarith
  · unfold reachScale at h6
    linarith
  · linarith
  · linarith
  · linarith

/-- The spectral, per-stage and cumulative error scales. -/
def spectralError (N : ℝ) := N ^ (-(1:ℝ)/3)
def spectralCut (N : ℝ) := N ^ (-(1:ℝ)/24)
def stageLoss (N : ℝ) := N ^ (-(1:ℝ)/20000)
def totalLoss (N : ℝ) := N ^ (-(1:ℝ)/40000)

theorem eventually_admissible (hc : 0 < C) (hA : 0 < A) (k : ℕ)
    (ha : a * ((48 + 16*k : ℕ) : ℝ) < 1/40000) :
    ∀ᶠ N : ℝ in atTop, ∀ w d σ, w ≤ N⁻¹ → Range A k d σ → N ^ (-a) ≤ 8*d →
      Admissible w C (spectralError N) d σ (spectralCut N) (totalLoss N) := by
  have hcap := (bound_capacity hA k hc).absorb ha
  have h₁ := absorb (show -(1:ℝ)/3 < -(1:ℝ)/24 * (2:ℕ) by norm_num) 2
  have h₂ := absorb (show -(1:ℝ)/3 < -(1:ℝ)/24 * (4:ℕ) by norm_num) (8*C)
  filter_upwards [eventually_ge_atTop 1, hcap, h₁, h₂] with N hN hcap' h₁' h₂'
  intro w d σ hw hR hd
  have hp : 0 < N := zero_lt_one.trans_le hN
  rw [Real.rpow_mul_natCast hp.le] at h₁' h₂'
  have hw' : N⁻¹ ≤ totalLoss N := by
    unfold totalLoss
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have hb : spectralCut N ^ 2 ≤ totalLoss N := by
    unfold spectralCut totalLoss
    rw [← Real.rpow_mul_natCast hp.le]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  exact admissible_of_capacity hc hA hR (by unfold spectralCut; positivity)
    (by unfold spectralError; positivity) h₁' h₂' (hw.trans hw') hb (by simpa only [totalLoss, neg_div] using hcap' d σ hR hd)

/-- The number of lifts is the integer part of (log Y)^10. A power
400000 lower bound for the cardinality suffices. -/
theorem lift_count {Y : ℝ} (hN : 0 < N) (hY : 0 ≤ Real.log Y)
    (hl : Real.log Y ^ 400000 ≤ N) :
    (⌊Real.log Y ^ 10⌋₊ : ℝ) * stageLoss N ≤ totalLoss N := by
  have hh : Real.log Y ^ 10 ≤ N ^ ((1:ℝ)/40000) := by
    have hf := Real.rpow_le_rpow (pow_nonneg hY 400000) hl (show (0:ℝ) ≤ 1/40000 by norm_num)
    rw [← Real.rpow_natCast_mul hY, show ((400000:ℕ):ℝ) * (1/40000) = (10:ℕ) by norm_num,
      Real.rpow_natCast] at hf
    exact hf
  have h := (Nat.floor_le (pow_nonneg hY 10)).trans hh
  unfold stageLoss totalLoss
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ N ^ (-(1:ℝ)/20000))).trans ?_
  rw [← Real.rpow_add hN, show (1:ℝ)/40000 + -1/20000 = -1/40000 by norm_num]

end Chowla.Paths
end
end

-- Chowla.Paths.Choices
/-! # Scalar and central choices for the endpoint-size threshold -/

noncomputable section
noncomputable section
namespace Chowla.Paths

variable {C d c J : ℝ}

/-- J = 0 gives the scalar threshold. In the central case J bounds the
number of sums of right horizontal constants for a pair of endpoints. -/
def testCut (C c d J : ℝ) := c * side C d ^ 4 / (1 + J)

theorem kappa_le_one (hc : 1 ≤ C) (hd : 0 < d) (hd1 : d ≤ 1) : kappa C d ≤ 1 := by
  have hc' := zero_lt_one.trans_le hc
  have h1 : d ^ 3 ≤ 1 := pow_le_one₀ hd.le hd1
  have h2 : d ^ 3 / C ≤ 1 := (div_le_one hc').mpr (h1.trans hc)
  have h3 := pow_le_one₀ (by positivity : 0 ≤ d ^ 3 / C) h2 (n := 2)
  refine (div_le_one (by positivity : 0 < 8 * (2 + 4 * C) ^ 2)).mpr (h3.trans ?_)
  have h4 := one_le_pow₀ (by linarith : 1 ≤ 2 + 4 * C) (n := 2)
  linarith

theorem side_le_one (hc : 1 ≤ C) (hd : 0 < d) (hd1 : d ≤ 1) : side C d ≤ 1 := by
  have h1 := mul_le_of_le_one_right hd.le (kappa_le_one hc hd hd1)
  unfold side
  linarith

theorem testCut_small (hc : 1 ≤ C) (hd : 0 < d) (hd1 : d ≤ 1)
    (hc₀ : 0 < c) (hsmall : 4 * C * c ≤ 1) (hj : 0 ≤ J) :
    0 < testCut C c d J ∧ C * testCut C c d J ≤ side C d / 2 / 2 := by
  have hc' := zero_lt_one.trans_le hc
  have hp := side_pos hc' hd
  have h1 : side C d ^ 4 ≤ side C d := by
    simpa only [pow_one] using pow_le_pow_of_le_one hp.le (side_le_one hc hd hd1)
      (show 1 ≤ 4 by decide)
  have h2 : testCut C c d J ≤ c * side C d :=
    (div_le_self (by positivity) (by linarith : 1 ≤ 1 + J)).trans
      (mul_le_mul_of_nonneg_left h1 hc₀.le)
  refine ⟨by unfold testCut; positivity,?_⟩
  linarith [mul_le_mul_of_nonneg_left h2 hc'.le, mul_le_mul_of_nonneg_right hsmall hp.le]

/-- One fixed power and one fixed constant work for both applications.
In particular no constant depends on the number of central lifting steps. -/
theorem testCut_range (hc : 0 < C) (hc₀ : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ ∀ d J : ℝ, 0 < d → d ≤ 1 → 0 ≤ J → (1+J) * d ≤ 1 →
      Range A 29 d (testCut C c d J) := by
  obtain ⟨a,ha,h⟩ := bound_side 1 1 hc
  refine ⟨c * a ^ 4, by positivity,?_⟩
  intro d J hd hd1 hj hj'
  have h1 : a * d ^ 7 ≤ side C d :=
    h d d ⟨hd,hd1,by simp⟩
  have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ a * d ^ 7) h1 4
  refine ⟨hd, hd1, ?_⟩
  rw [testCut, le_div_iff₀ (by positivity)]
  calc
    _ = c * (a * d ^ 7) ^ 4 * ((1+J)*d) := by ring
    _ ≤ c * (a * d ^ 7) ^ 4 := mul_le_of_le_one_right (by positivity) hj'
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hc₀.le

end Chowla.Paths
end
end

-- Chowla.Paths.Stage
/-! # Quantitative choices for one lift

The same estimates apply for the scalar cutoff and for the smaller
central cutoff. All constants below are independent of the input graph.
-/

noncomputable section
noncomputable section
open Filter
namespace Chowla.Paths

variable {A C c d J N σ a t b α θ w e D : ℝ}

structure StageParams (N t D σ α θ w e : ℝ) : Prop where
  small : 24 * σ ≤ t ^ 3
  large : 8 ≤ t ^ 3 * N
  start : w ≤ σ
  strong : w ≤ θ
  fraction : θ ≤ 1
  major : spectralError N ≤ e
  loss : (2 + 20 * (2/D) ^ 6) * e ≤ stageLoss N

/-- The first two entries pay for the initial and strong cluster thresholds.
The third pays for the propagation over six weak steps. -/
def stageCapacity (C d σ : ℝ) :=
  let t := side C d / 2
  let D := floorDeg C d σ / 2
  let α := t ^ 3 / 4
  min σ (min (α * (beta C d σ / 2) / 3000) (α * D ^ 6 / 1000000))

theorem bound_stageCapacity (hA : 0 < A) (hC : 0 < C) :
    PowerBound A 29 1557 (stageCapacity C) := by
  have h2 : (0:ℝ) < 2 := by norm_num
  have hα := (((bound_side A 29 hC).div h2).pow 3).div (show (0:ℝ) < 4 by norm_num)
  have hb := (bound_beta hA 29 hC).div h2
  have hD := (bound_floorDeg hA 29 hC).div h2
  have hθ := (hα.mul hb).div (show (0:ℝ) < 3000 by norm_num)
  have hlast := (hα.mul (hD.pow 6)).div (show (0:ℝ) < 1000000 by norm_num)
  exact ((PowerBound.sigma hA 29).weaken (by decide : 29 ≤ 1557)).min
    ((hθ.weaken (by decide)).min hlast)

theorem stage_loss_bound (hN : 1 ≤ N) (hd : 0 < D) (hd1 : D ≤ 1) (hp : 0 < α)
    (hcap : stageLoss N ≤ α * D ^ 6 / 1000000) :
    (2 + 20 * (2 / D) ^ 6) * (600 * N ^ (-(1:ℝ)/10000) / α) ≤ stageLoss N := by
  have hN' := zero_lt_one.trans_le hN
  have hs : 0 < stageLoss N := by unfold stageLoss; positivity
  have hw : N ^ (-(1:ℝ)/10000) = stageLoss N * stageLoss N := by
    unfold stageLoss
    rw [← Real.rpow_add hN']
    norm_num
  rw [hw]
  have h1 : (2 * D ^ 6 + 20 * 2 ^ 6) * 600 ≤ 1000000 := by
    linarith [pow_le_one₀ hd.le hd1 (n := 6)]
  have h2 : (2 * D ^ 6 + 20 * 2 ^ 6) * 600 * stageLoss N ≤ α * D ^ 6 := by
    linarith [mul_le_mul_of_nonneg_right h1 hs.le]
  field_simp
  linarith [mul_le_mul_of_nonneg_right h2 hs.le]

theorem beta_le_one (hc : 1 ≤ C) (hd : 0 < d) (hd1 : d ≤ 1)
    (hs : 0 ≤ σ) (hs1 : σ ≤ 1) : beta C d σ ≤ 1 := by
  have hk := kappa_pos (zero_lt_one.trans_le hc) hd
  have hk1 := kappa_le_one hc hd hd1
  have hsq := pow_le_one₀ hs hs1 (n := 2)
  have hp := (mul_le_of_le_one_right hk.le hsq).trans hk1
  have h1 : pairThreshold (kappa C d) σ ≤ 1 := by unfold pairThreshold; linarith
  have h2 : 0 ≤ pairThreshold (kappa C d) σ := by unfold pairThreshold; positivity
  have h3 := (mul_le_of_le_one_right (mul_nonneg hk.le h2) hsq).trans
    ((mul_le_of_le_one_right hk.le h1).trans hk1)
  have h4 : kappa C d * pairThreshold (kappa C d) σ * σ ^ 2 / 8 ≤ 1 := by linarith
  unfold beta pathThreshold
  linarith [pow_le_one₀ (by positivity) h4 (n := 2)]

theorem stage_small (hc : 1 ≤ C) (hpos : 0 < c) (hc₁ : 192*c ≤ 1)
    (hd : 0 < d) (hd1 : d ≤ 1) (hj : 0 ≤ J) :
    24 * testCut C c d J ≤ (side C d / 2) ^ 3 := by
  have hs := side_pos (zero_lt_one.trans_le hc) hd
  have h1 : side C d ^ 4 ≤ side C d ^ 3 :=
    pow_le_pow_of_le_one hs.le (side_le_one hc hd hd1) (by decide)
  have h2 : testCut C c d J ≤ c * side C d ^ 3 :=
    (div_le_self (by positivity) (by linarith : 1 ≤ 1 + J)).trans
      (mul_le_mul_of_nonneg_left h1 hpos.le)
  linarith [mul_le_mul_of_nonneg_right hc₁ (pow_nonneg hs.le 3)]

theorem stage_of_capacity (hN : 1 ≤ N) (hc : 1 ≤ C) (hd : 0 < d) (hd1 : d ≤ 1)
    (hsmall : 24 * σ ≤ (side C d / 2) ^ 3) (hcap : stageLoss N ≤ stageCapacity C d σ) :
    let t := side C d / 2
    let D := floorDeg C d σ / 2
    let α := t ^ 3 / 4
    let θ := α * (beta C d σ / 2) / 3000
    let w := N ^ (-(1:ℝ)/10000)
    StageParams N t D σ α θ w (600 * w / α) := by
  let t := side C d / 2
  let D := floorDeg C d σ / 2
  let α := t ^ 3 / 4
  let θ := α * (beta C d σ / 2) / 3000
  let w := N ^ (-(1:ℝ)/10000)
  have hN' := zero_lt_one.trans_le hN
  have hC := zero_lt_one.trans_le hc
  have hT : 0 < t := half_pos (side_pos hC hd)
  have ht1 : t ≤ 1 := by unfold t; linarith [side_le_one hc hd hd1]
  have ht3 := pow_le_one₀ hT.le ht1 (n := 3)
  have hα : 0 < α := by unfold α; positivity
  have hα1 : α ≤ 1 := by unfold α; linarith
  have hw : 0 < w := by unfold w; positivity
  have hw₁ : w ≤ stageLoss N :=
    Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have hw₂ : N⁻¹ ≤ w := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  simp only [stageCapacity, le_min_iff] at hcap
  obtain ⟨ha,hb,hc'⟩ := hcap
  have hs : 0 < σ := hw.trans_le (hw₁.trans ha)
  change 24 * σ ≤ t ^ 3 at hsmall
  have hs1 : σ ≤ 1 := by linarith
  have hβ := beta_le_one hc hd hd1 hs.le hs1
  have hθ : θ ≤ α / 3000 := by
    unfold θ
    linarith [mul_le_of_le_one_right hα.le (by linarith : beta C d σ / 2 ≤ 1)]
  have hD : 0 < D := half_pos (floorDeg_pos hC hd hs)
  have hD1 : D ≤ 1 := by
    have hle : floorDeg C d σ ≤ side C d := min_le_left _ _
    unfold D
    linarith [side_le_one hc hd hd1]
  refine ⟨hsmall,?_,hw₁.trans ha,hw₁.trans hb,?_,?_,stage_loss_bound hN hD hD1 hα hc'⟩
  · have h₁ := hw₂.trans ((hw₁.trans hb).trans hθ)
    rw [← one_div, div_le_iff₀ hN'] at h₁
    change 8 ≤ t ^ 3 * N
    unfold α at h₁
    linarith
  · change θ ≤ 1
    linarith
  · have h₁ : spectralError N ≤ w :=
      Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    refine h₁.trans ((le_div_iff₀ hα).mpr ?_)
    change w * α ≤ 600 * w
    linarith [mul_le_of_le_one_right hw.le hα1]

/-- Quantitative geometric stage for either endpoint-size threshold. -/
theorem eventually_stage (hc : 1 ≤ C) (hp : 0 < c) (hc₁ : 192*c ≤ 1)
    (ha : a * 1557 < 1/20000) :
    ∀ᶠ N : ℝ in atTop, ∀ d J, 0 < d → d ≤ 1 → 0 ≤ J → (1+J)*d ≤ 1 → N ^ (-a) ≤ 8*d →
      let σ := testCut C c d J
      let t := side C d / 2
      let D := floorDeg C d σ / 2
      let α := t ^ 3 / 4
      let θ := α * (beta C d σ / 2) / 3000
      let w := N ^ (-(1:ℝ)/10000)
      StageParams N t D σ α θ w (600*w/α) := by
  have hC := zero_lt_one.trans_le hc
  obtain ⟨A,hA,h⟩ := testCut_range hC hp
  have ha' : a * ((1557:ℕ):ℝ) < 1/20000 := by norm_num; exact ha
  filter_upwards [eventually_ge_atTop 1,(bound_stageCapacity hA hC).absorb ha'] with N hN hcap
  intro d J hd hd1 hj hj' hdens
  exact stage_of_capacity hN hc hd hd1 (stage_small hc hp hc₁ hd hd1 hj)
    (by simpa only [stageLoss, neg_div] using hcap d _ (h d J hd hd1 hj hj') hdens)

end Chowla.Paths
end
end

-- Chowla.Paths.PrimeBudget
/-! # The logarithmic iteration budget for dyadic primes -/

noncomputable section
noncomputable section
open Finset Filter
namespace Chowla.Paths

open Chowla.PrimeTwist ErdosGRH

variable {N Y Q a A C : ℝ}

/-- Even rounding the number of lifts upwards fits the cumulative budget. -/
theorem lift_count_ceil (hN : 0 < N) (hY : 2 ≤ Real.log Y)
    (hl : Real.log Y ^ 440000 ≤ N) :
    (⌈Real.log Y ^ 10⌉₊ : ℝ) * stageLoss N ≤ totalLoss N := by
  have hy : 1 ≤ Real.log Y := by linarith
  have hh : Real.log Y ^ 11 ≤ N ^ ((1:ℝ)/40000) := by
    have hf := Real.rpow_le_rpow (pow_nonneg (zero_le_one.trans hy) 440000) hl
      (show (0:ℝ) ≤ 1/40000 by norm_num)
    rw [← Real.rpow_natCast_mul (zero_le_one.trans hy),
      show ((440000:ℕ):ℝ) * (1/40000) = (11:ℕ) by norm_num,
      Real.rpow_natCast] at hf
    exact hf
  have hc : (⌈Real.log Y ^ 10⌉₊ : ℝ) ≤ Real.log Y ^ 11 := by
    refine (Nat.ceil_lt_add_one (pow_nonneg (zero_le_one.trans hy) 10)).le.trans ?_
    rw [pow_succ _ 10]
    have h₁ := one_le_pow₀ hy (n := 10)
    linarith [mul_le_mul_of_nonneg_left hY (zero_le_one.trans h₁)]
  unfold stageLoss totalLoss
  refine (mul_le_mul_of_nonneg_right (hc.trans hh) (by positivity : 0 ≤ N ^ (-(1:ℝ)/20000))).trans ?_
  rw [← Real.rpow_add hN, show (1:ℝ)/40000 + -1/20000 = -1/40000 by norm_num]

theorem scale_card_lower (hy : 8 ≤ Real.log Y)
    (hq : Real.log Y ^ 1000000 ≤ Q) (hup : Q ≤ Y)
    (hcount : Q / Real.log Q ≤ 8 * N) : Real.log Y ^ 440000 ≤ N := by
  have h1 : 1 ≤ Real.log Y := by linarith
  have h0 := zero_le_one.trans h1
  have hqy : Real.log Y ≤ Q := by
    exact (show Real.log Y ≤ Real.log Y ^ 1000000 by
      simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1 ≤ 1000000 by decide)).trans hq
  have hq1 : 1 < Q := by linarith
  have hlog := Real.log_le_log (zero_lt_one.trans hq1) hup
  have h2 : 8 * Real.log Y ^ 440000 * Real.log Q ≤ Q := by
    calc
      _ ≤ Real.log Y * Real.log Y ^ 440000 * Real.log Y := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hy (pow_nonneg h0 _)) hlog
          (Real.log_pos hq1).le (mul_nonneg h0 (pow_nonneg h0 _))
      _ = Real.log Y ^ 440002 := by
        rw [pow_succ _ 440001, pow_succ _ 440000, mul_comm (Real.log Y)]
      _ ≤ _ := (pow_le_pow_right₀ h1 (show 440002 ≤ 1000000 by decide)).trans hq
  have h3 := (le_div_iff₀ (Real.log_pos hq1)).mpr h2
  exact le_of_mul_le_mul_left (h3.trans hcount) (by norm_num)

theorem dyadic_upper (hq : 2 ≤ Q) (hy : Q ^ 3 ≤ Y) :
    ((dyadicPrimes Q).card : ℝ) ≤ Y := by
  have hp : 0 < Q := by linarith
  have hcard : (dyadicPrimes Q).card ≤ ⌈2*Q⌉₊ := by
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Ico]
    exact Nat.sub_le _ _
  refine (Nat.cast_le.mpr hcard).trans ((Nat.ceil_lt_add_one (by positivity)).le.trans ?_)
  have hh : 4 ≤ Q ^ 2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hh hp.le]

/-- Uniform in Q and in both the scalar and central choices of σ. -/
theorem eventually_dyadic_budget (hGRH : DirichletLNonvanishingRightOfHalf)
    (hc : 0 < C) (hA : 0 < A) (k : ℕ)
    (ha : a * ((48 + 16*k : ℕ) : ℝ) < 1/40000) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
    let N : ℝ := (dyadicPrimes Q).card
    0 < N ∧ N ≤ Y ∧ (⌈Real.log Y ^ 10⌉₊ : ℝ) * stageLoss N ≤ totalLoss N ∧
      ∀ d σ, Range A k d σ → N ^ (-a) ≤ 8*d →
        Admissible (1 / Y) C (spectralError N) d σ (spectralCut N) (totalLoss N) := by
  obtain ⟨Q₀,hQ₀⟩ := eventually_atTop.mp (eventually_dyadic_lower hGRH)
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (eventually_admissible hc hA k ha)
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop 8),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop Q₀),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop N₀)] with Y hy hq hn
  intro Q hQ hub
  let N : ℝ := (dyadicPrimes Q).card
  have h1 : 1 ≤ Real.log Y := by linarith
  have hpow (i : ℕ) (hi : 1 ≤ i) : Real.log Y ≤ Real.log Y ^ i := by
    simpa only [pow_one] using pow_le_pow_right₀ h1 hi
  have hl : Real.log Y ≤ Q := (hpow _ (by decide)).trans hQ
  have hq2 : 2 ≤ Q := by linarith
  have hqy : Q ≤ Y := by
    have hq1 : 1 ≤ Q := by linarith
    exact (show Q ≤ Q ^ 3 by
      simpa only [pow_one] using pow_le_pow_right₀ hq1 (show 1 ≤ 3 by decide)).trans hub
  have hL : Real.log Y ^ 440000 ≤ N :=
    scale_card_lower hy hQ hqy (hQ₀ Q (hq.trans hl))
  have hN' : Real.log Y ≤ N := (hpow _ (by decide)).trans hL
  have hN : 0 < N := by linarith
  have hNY : N ≤ Y := dyadic_upper hq2 hub
  refine ⟨hN,hNY,lift_count_ceil hN (by linarith) hL,?_⟩
  intro d σ hR hd
  apply hN₀ N (hn.trans hN') _ _ _ _ hR hd
  rw [← one_div]
  exact one_div_le_one_div_of_le hN hNY

end Chowla.Paths
end
end

-- Chowla.Paths.Cross
/-! # A rectangular upper bound from the quadratic error estimate -/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} [Fintype α] {w ε C : ℝ} {E T : α → α → ℝ}

theorem form_add (E : α → α → ℝ) (f g : α → ℝ) (w : ℝ) :
    form w E univ univ (fun x => f x + g x) (fun x => f x + g x) =
      form w E univ univ f f + form w E univ univ f g +
        (form w E univ univ g f + form w E univ univ g g) := by
  simp only [form, add_mul, mul_add, avg_add]
  ring

theorem form_diff (E : α → α → ℝ) (f g : α → ℝ) (w : ℝ) :
    form w E univ univ (fun x => f x - g x) (fun x => f x - g x) =
      form w E univ univ f f - form w E univ univ f g -
        (form w E univ univ g f - form w E univ univ g g) := by
  simp only [form, sub_mul, mul_sub, avg_sub]
  ring

theorem dot_parallelogram (f g : α → ℝ) (w : ℝ) :
    dot w univ (fun x => f x + g x) (fun x => f x + g x) +
      dot w univ (fun x => f x - g x) (fun x => f x - g x) =
      2 * (dot w univ f f + dot w univ g g) := by
  simp only [dot, add_mul, mul_add, sub_mul, mul_sub, avg_add, avg_sub]
  ring

/-- Polarization without a symmetry assumption on the error kernel. -/
theorem SmallForm.cross (he : SmallForm w ε E) (f g : α → ℝ) :
    form w E univ univ f g + form w E univ univ g f ≤
      ε * (dot w univ f f + dot w univ g g) := by
  have h1 := (abs_le.mp (he (fun x => f x + g x))).2
  have h2 := (abs_le.mp (he (fun x => f x - g x))).1
  rw [form_add] at h1
  rw [form_diff] at h2
  have h3 := congrArg (ε * ·) (dot_parallelogram f g w)
  linarith

theorem Majorant.rect (h : Majorant w C ε T) (ht : Bounds w T) (s t : Finset α) :
    edges w T s t ≤ C * mass w s * mass w t + ε * (mass w s + mass w t) / 2 := by
  classical
  obtain ⟨E,he,hs⟩ := h.error
  have hr := hs.cross (ind s) (ind t)
  rw [form_ind, form_ind, dot_ind, dot_ind] at hr
  have hb (a b : Finset α) :
      edges w T a b ≤ mass w a * (mass w b * C) + edges w E a b := by
    have hle : edges w T a b ≤ total w (fun x y => C + E x y) a b :=
      edges_le ht.hw fun _ _ _ _ => he _ _
    rw [total_add w a b (fun _ _ => C) E, total_const] at hle
    exact hle
  linarith [hb s t, hb t s, edges_swap ht.symm w s t]

end Chowla.Paths
end
end

-- Chowla.Paths.Unreached
/-! # Counting vertices left outside the strong and weak walks -/

noncomputable section
noncomputable section
open Finset
open scoped Classical
namespace Chowla.Paths

variable {α : Type*}
  {S A B : Finset α} {Ts Tw T : α → α → ℝ} {n : ℕ} {x y : α}

/-- Four strong steps followed by at most n weak steps. -/
def Arrives (Ts Tw : α → α → ℝ) (S : Finset α) (n : ℕ) (x : α) : Prop :=
  ∃ y, Reaches Ts S 4 y ∧ Reaches Tw {y} n x

def missing (Ts Tw : α → α → ℝ) (S : Finset α) (n : ℕ) (A : Finset α) : Finset α :=
  A.filter fun x => ¬ Arrives Ts Tw S n x

theorem mem_missing :
    x ∈ missing Ts Tw S n A ↔ x ∈ A ∧ ¬ Arrives Ts Tw S n x := mem_filter

theorem missing_subset (Ts Tw : α → α → ℝ) (S : Finset α) (n : ℕ) (A : Finset α) :
    missing Ts Tw S n A ⊆ A := filter_subset _ _

theorem Arrives.more (h : Arrives Ts Tw S n x) : Arrives Ts Tw S (n+1) x := by
  obtain ⟨z,hz,hx⟩ := h
  exact ⟨z,hz,hx.more⟩

theorem Arrives.step (h : Arrives Ts Tw S n x) (he : 0 < Tw x y) :
    Arrives Ts Tw S (n+1) y := by
  obtain ⟨z,hz,hx⟩ := h
  exact ⟨z,hz,hx.step he⟩

theorem Arrives.strong (Tw : α → α → ℝ) (h : Reaches Ts S 4 x) :
    Arrives Ts Tw S 0 x :=
  ⟨x,h,Reaches.start _ (mem_singleton_self _)⟩

variable [Fintype α] {w e t σ β : ℝ}

/-- The strong phase of propagation. -/
theorem missing_strong (h : Bounds w T) (hs : Bounds w Ts) (hle : ∀ x y, Ts x y ≤ T x y)
    (hp : PathBound w T A σ β)
    (hloss : edges w T univ univ - edges w Ts univ univ < β / 4)
    (hS : S ⊆ A) (hSm : σ ≤ mass w S) (Tw : α → α → ℝ) :
    mass w (missing Ts Tw S 0 A) < σ := by
  by_contra! hm
  let R := missing Ts Tw S 0 A
  have hq : 0 < quad w Ts S R := by
    linarith [hp S hS R (missing_subset _ _ _ _ _) hSm hm, quad_loss h hs hle S R]
  obtain ⟨a,ha,b,c,d,x,hx,hab,hbc,hcd,hdx⟩ := exists_path hs hq
  exact (mem_missing.mp hx).2
    (Arrives.strong Tw (((((Reaches.start Ts ha).step hab).step hbc).step hcd).step hdx))

theorem no_edges_arrived (hw : Bounds w Tw) (hx : x ∈ missing Ts Tw S (n+1) B)
    (A : Finset α) : deg w Tw x A = deg w Tw x (missing Ts Tw S n A) := by
  unfold deg missing
  rw [avg_filter]
  apply avg_congr
  intro y _
  split
  · rfl
  · rename_i h
    have ha := Classical.byContradiction h
    refine le_antisymm (le_of_not_gt ?_) (hw.nonneg _ _)
    intro he
    exact (mem_missing.mp hx).2 (ha.step (he.trans_eq (hw.symm x y)))

/-- At the next step every unavailable edge either has already been
deleted, or points to a vertex missed at the previous step. -/
theorem missing_edges (h : Bounds w T) (hw : Bounds w Tw) (hle : ∀ x y, Tw x y ≤ T x y)
    (hloss : edges w T univ univ - edges w Tw univ univ ≤ e)
    (hd : ∀ x ∈ B, t ≤ deg w T x A) (Ts : α → α → ℝ) (S : Finset α) (n : ℕ) :
    t * mass w (missing Ts Tw S (n+1) B) ≤
      e + edges w T (missing Ts Tw S (n+1) B) (missing Ts Tw S n A) := by
  let R := missing Ts Tw S (n+1) B
  let P := missing Ts Tw S n A
  have h1 (x : α) (hx : x ∈ R) :
      t ≤ (deg w T x univ - deg w Tw x univ) + deg w T x P := by
    have hd' := hd x (mem_missing.mp hx).1
    have hh : deg w Tw x P ≤ deg w T x P := avg_le h.hw fun y _ => hle x y
    have he : deg w Tw x A = deg w Tw x P := no_edges_arrived hw hx A
    linarith [deg_loss h.hw hle x A]
  have h2 := avg_le h.hw (s := R) (f := fun _ => t)
    (g := fun x => (deg w T x univ - deg w Tw x univ) + deg w T x P) h1
  rw [avg_const, avg_add, mul_comm] at h2
  refine h2.trans (add_le_add ?_ le_rfl)
  refine le_trans (avg_mono h.hw (subset_univ R) (fun x _ =>
    sub_nonneg.mpr (show deg w Tw x univ ≤ deg w T x univ from avg_le h.hw fun y _ => hle x y))) ?_
  rw [avg_sub]
  exact hloss

variable [DecidableEq α]

theorem missing_new (h : Bounds w T) (hw : Bounds w Tw) (hle : ∀ x y, Tw x y ≤ T x y)
    (hloss : edges w T univ univ - edges w Tw univ univ ≤ e)
    (hd : ∀ x ∈ B \ A, t ≤ deg w T x A) (Ts : α → α → ℝ) (S : Finset α) (n : ℕ) :
    t * mass w (missing Ts Tw S (n+1) (B \ A)) ≤ e + mass w (missing Ts Tw S n A) := by
  refine (missing_edges h hw hle hloss hd Ts S n).trans (add_le_add le_rfl ?_)
  rw [edges_swap h.symm]
  exact h.edges_mass _ _

omit [Fintype α] in
theorem missing_union (hw : 0 ≤ w) (Ts Tw : α → α → ℝ) (S A B : Finset α) (n : ℕ) :
    mass w (missing Ts Tw S (n+1) B) ≤
      mass w (missing Ts Tw S n A) + mass w (missing Ts Tw S (n+1) (B \ A)) := by
  have hs : missing Ts Tw S (n+1) B ⊆
      missing Ts Tw S n A ∪ missing Ts Tw S (n+1) (B \ A) := by
    intro x hx
    obtain ⟨hb, hn⟩ := mem_missing.mp hx
    by_cases ha : x ∈ A
    · exact mem_union.mpr (.inl (mem_missing.mpr ⟨ha,fun h => hn h.more⟩))
    · exact mem_union.mpr (.inr (mem_missing.mpr ⟨mem_sdiff.mpr ⟨hb,ha⟩,hn⟩))
  refine (mass_mono hw hs).trans ?_
  unfold mass
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_union_le _ _) hw

theorem missing_step (h : Bounds w T) (hw : Bounds w Tw) (hle : ∀ x y, Tw x y ≤ T x y)
    (hloss : edges w T univ univ - edges w Tw univ univ ≤ e) (he : 0 ≤ e)
    (ht : 0 < t) (ht' : t ≤ 1) (hd : ∀ x ∈ B \ A, t ≤ deg w T x A)
    (Ts : α → α → ℝ) (S : Finset α) (n : ℕ) :
    e + mass w (missing Ts Tw S (n+1) B) ≤ (e + mass w (missing Ts Tw S n A)) * (2 / t) := by
  rw [← mul_div_assoc, le_div_iff₀ ht]
  have h1 := mul_le_mul_of_nonneg_left (missing_union h.hw Ts Tw S A B n) ht.le
  have h2 := mul_le_of_le_one_right (add_nonneg he
    (mass_nonneg h.hw (missing Ts Tw S n A))) ht'
  linarith [missing_new h hw hle hloss hd Ts S n]

end Chowla.Paths
end
end

-- Chowla.Paths.Spread
/-! # Propagating the strong and weak walks

The first weak step uses the comparison from the original graph. The next
five use only the degree conditions and the unit column sum bound.
-/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} [Fintype α] [DecidableEq α] {w C ε t d σ β e : ℝ}
  {T Ts Tw : α → α → ℝ} {U W S : Finset α} {V : ℕ → Finset α}

theorem Design.side_le_one (h : Design w T U W V t d σ β) : t ≤ 1 := by
  have hp : 0 < mass w U := (h.dpos.trans_le h.small).trans_le h.left
  have hu : U.Nonempty := by
    by_contra! hh
    simp [hh,mass] at hp
  obtain ⟨x,hx⟩ := hu
  exact (h.toRight x hx).trans (h.bounds.deg_le _ _)

theorem missing_first (h : Design w T U W V t d σ β) (hc : Majorant w C ε T)
    (hm : mass w (univ : Finset α) ≤ 2) (hw : Bounds w Tw)
    (hle : ∀ x y, Tw x y ≤ T x y)
    (hloss : edges w T univ univ - edges w Tw univ univ ≤ e)
    (he : ε ≤ e) (hsig : C * σ ≤ t / 2) (hu : mass w (missing Ts Tw S 0 U) < σ) :
    e + mass w (missing Ts Tw S 1 W) ≤ 4 * e * (2 / t) := by
  let A := missing Ts Tw S 0 U
  let B := missing Ts Tw S 1 W
  have ht := h.dpos.trans_le h.small
  have ha : C * mass w A ≤ t / 2 :=
    (mul_le_mul_of_nonneg_left hu.le hc.nonneg).trans hsig
  have h₁ : t * mass w B ≤ e + edges w T B A :=
    missing_edges h.bounds hw hle hloss h.toLeft Ts S 0
  have h₂ := hc.rect h.bounds B A
  have h₃ : mass w B + mass w A ≤ 4 := by
    linarith [(mass_mono h.bounds.hw (subset_univ B)).trans hm,
      (mass_mono h.bounds.hw (subset_univ A)).trans hm]
  have h₄ := mul_le_mul_of_nonneg_right ha (mass_nonneg h.bounds.hw B)
  have h₅ := mul_le_mul_of_nonneg_left h₃ hc.eps
  have h₆ : t * mass w B ≤ 6 * e := by linarith
  rw [← mul_div_assoc, le_div_iff₀ ht]
  change (e + mass w B) * t ≤ _
  have he' := hc.eps.trans he
  linarith [mul_le_of_le_one_right he' h.side_le_one]

theorem missing_layers (h : Design w T U W V t d σ β)
    (hw : Bounds w Tw) (hle : ∀ x y, Tw x y ≤ T x y)
    (hloss : edges w T univ univ - edges w Tw univ univ ≤ e)
    (he : 0 ≤ e) (hW : e + mass w (missing Ts Tw S 1 W) ≤ 4 * e * (2 / t))
    (i : ℕ) (hi : i ≤ 4) :
    e + mass w (missing Ts Tw S (2+i) (V i)) ≤
      4 * e * (2 / t) ^ 2 * (2 / d) ^ i := by
  have ht := h.dpos.trans_le h.small
  induction i with
  | zero =>
    have h₀ : ∀ x ∈ V 0 \ W, t ≤ deg w T x W := by
      intro x hx
      rw [h.start] at hx
      obtain ⟨hmem,hn⟩ := mem_sdiff.mp hx
      exact h.toRight x ((mem_union.mp hmem).resolve_right hn)
    have h₁ := missing_step h.bounds hw hle hloss he ht h.side_le_one h₀ Ts S 1
    refine h₁.trans ?_
    rw [pow_zero,mul_one,sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hW (by positivity)
  | succ i ih =>
    have h₁ := missing_step h.bounds hw hle hloss he h.dpos
      (h.small.trans h.side_le_one) (h.new i hi) Ts S (2+i)
    refine h₁.trans ?_
    rw [pow_succ (2/d), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hi))
      (div_nonneg (by norm_num) h.dpos.le)

/-- Quantitative exceptional mass with separate dependence on both the
bipartite degree threshold t and the new-layer threshold d. -/
theorem Design.spread_sharp (h : Design w T U W V t d σ β) (hc : Majorant w C ε T)
    (hm : mass w (univ : Finset α) ≤ 2) (hs : Bounds w Ts) (hw : Bounds w Tw)
    (h₁ : ∀ x y, Ts x y ≤ T x y) (h₂ : ∀ x y, Tw x y ≤ T x y)
    (hsLoss : edges w T univ univ - edges w Ts univ univ < β / 4)
    (hwLoss : edges w T univ univ - edges w Tw univ univ ≤ e)
    (he : ε ≤ e) (hsig : C * σ ≤ t / 2) (hS : S ⊆ U) (hSm : σ ≤ mass w S) :
    ∃ R ⊆ V 4, mass w R ≤ 4 * e * (2 / t) ^ 2 * (2 / d) ^ 4 ∧
      ∀ x ∈ V 4 \ R, ∃ y, Reaches Ts S 4 y ∧ Reaches Tw {y} 6 x := by
  have hu := missing_strong h.bounds hs h₁ h.paths hsLoss hS hSm Tw
  have hW := missing_first h hc hm hw h₂ hwLoss he hsig hu
  have he' := hc.eps.trans he
  have hL := missing_layers h hw h₂ hwLoss he' hW 4 le_rfl
  refine ⟨missing Ts Tw S 6 (V 4), missing_subset _ _ _ _ _,
    (le_add_of_nonneg_left he').trans hL, ?_⟩
  intro x hx
  obtain ⟨hx',hn⟩ := mem_sdiff.mp hx
  exact Classical.byContradiction fun hne => hn (mem_missing.mpr ⟨hx',hne⟩)

/-- Four strong steps and six weak steps suffice at every surviving layer. -/
theorem Design.spread (h : Design w T U W V t d σ β) (hc : Majorant w C ε T)
    (hm : mass w (univ : Finset α) ≤ 2) (hs : Bounds w Ts) (hw : Bounds w Tw)
    (h₁ : ∀ x y, Ts x y ≤ T x y) (h₂ : ∀ x y, Tw x y ≤ T x y)
    (hsLoss : edges w T univ univ - edges w Ts univ univ < β / 4)
    (hwLoss : edges w T univ univ - edges w Tw univ univ ≤ e)
    (he : ε ≤ e) (hsig : C * σ ≤ t / 2) (hS : S ⊆ U) (hSm : σ ≤ mass w S) :
    ∃ R ⊆ V 4, mass w R ≤ 10 * e * (2 / d) ^ 6 ∧
      ∀ x ∈ V 4 \ R, ∃ y, Reaches Ts S 4 y ∧ Reaches Tw {y} 6 x := by
  obtain ⟨R,hR,hmR,hr⟩ := h.spread_sharp hc hm hs hw h₁ h₂ hsLoss hwLoss he hsig hS hSm
  have he' := hc.eps.trans he
  have hd := h.dpos
  have ht := hd.trans_le h.small
  refine ⟨R,hR,hmR.trans ?_,hr⟩
  rw [show (6 : ℕ) = 2 + 4 from rfl, pow_add, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact mul_le_mul (by linarith)
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by norm_num) hd h.small) _)
    (sq_nonneg _) (by positivity)

end Chowla.Paths
end
end

-- Chowla.Lift.Kernel
/-! # From labelled edges to normalized kernels -/

noncomputable section

namespace Chowla.Lift

open Finset Chowla.Paths
noncomputable section

variable {α : Type*} {E F : Edges α} {P : Finset ℕ}
  {X φ : α → ℝ} {Y Q ε t d σ β : ℝ} {k : ℕ}
  {W U : Finset α} {V : ℕ → Finset α}

/-- Symmetry including the order of the prime labels. -/
def Balanced (E : Edges α) : Prop :=
  ∀ ⦃x y p q⦄, (p,q) ∈ E x y → (q,p) ∈ E y x

theorem Balanced.card (h : Balanced E) (x y : α) : (E x y).card = (E y x).card := by
  have hle (a b : α) : (E a b).card ≤ (E b a).card := by
    apply card_le_card_of_injOn Prod.swap _ Prod.swap_injective.injOn
    rintro ⟨p,q⟩ hp
    exact h hp
  exact le_antisymm (hle _ _) (hle _ _)

theorem Positions.sub (h : Positions E X P Y Q) (hle : F ≤ E) :
    Positions F X P Y Q :=
  { h with
    labels := fun {x y _ _} hp => h.labels (hle x y hp)
    loc := fun {x y _ _} hp => h.loc (hle x y hp) }

theorem Phase.sub (h : Phase E φ k ε) (hle : F ≤ E) : Phase F φ k ε :=
  fun {x y _ _} hp => h (hle x y hp)

/-- Keep all labels on the indicated induced subgraph. -/
def induced [DecidableEq α] (E : Edges α) (S : Finset α) : Edges α :=
  fun x y => if x ∈ S ∧ y ∈ S then E x y else ∅

@[simp] theorem mem_induced [DecidableEq α] {x y : α} {p q : ℕ} {S : Finset α} :
    (p,q) ∈ induced E S x y ↔ x ∈ S ∧ y ∈ S ∧ (p,q) ∈ E x y := by
  rw [induced, ← and_assoc]
  split <;> simp_all

theorem induced_le [DecidableEq α] (E : Edges α) (S : Finset α) : induced E S ≤ E := by
  rintro x y ⟨p,q⟩ h
  exact (mem_induced.mp h).2.2

theorem Balanced.induced [DecidableEq α] (h : Balanced E) (S : Finset α) :
    Balanced (induced E S) := by
  intro x y p q he
  obtain ⟨hx,hy,hp⟩ := mem_induced.mp he
  exact mem_induced.mpr ⟨hy,hx,h hp⟩

def kernel (Y : ℝ) (P : Finset ℕ) (E : Edges α) (x y : α) : ℝ :=
  (E x y).card * Y / (P.card : ℝ)^2

theorem kernel_mono (hY : 0 ≤ Y) (hle : F ≤ E) (P : Finset ℕ) (x y : α) :
    kernel Y P F x y ≤ kernel Y P E x y := by
  unfold kernel
  gcongr
  exact hle x y

theorem kernel_induced [DecidableEq α] (Y : ℝ) (P : Finset ℕ) (E : Edges α) (S : Finset α) :
    kernel Y P (induced E S) = cut (kernel Y P E) S := by
  funext x y
  by_cases h : x ∈ S ∧ y ∈ S <;> simp [cut,kernel,induced,h]

theorem kernel_degree [DecidableEq α] (hY : 0 < Y)
    (E : Edges α) (P : Finset ℕ) (x : α) (S : Finset α) :
    deg (1/Y) (kernel Y P E) x S = (row E S x).card / (P.card : ℝ)^2 := by
  simp only [deg,avg,kernel,div_eq_mul_inv,← sum_mul,row_card,Nat.cast_sum]
  field_simp

theorem kernel_edges [DecidableEq α] (hY : 0 < Y)
    (E : Edges α) (P : Finset ℕ) (S T : Finset α) :
    edges (1/Y) (kernel Y P E) S T = countEdges E S T / (Y * (P.card : ℝ)^2) := by
  simp only [edges, avg, kernel_degree hY, count_rows]
  simp only [div_eq_mul_inv, ← sum_mul]
  ring

theorem kernel_pos {x y : α} (hY : 0 < Y) (hP : 0 < P.card) :
    0 < kernel Y P E x y ↔ (E x y).Nonempty := by
  rw [kernel,lt_div_iff₀ (by positivity), zero_mul, mul_pos_iff_of_pos_right hY, Nat.cast_pos,
    card_pos]

theorem mass_ge (hY : 0 < Y) {S : Finset α} : t ≤ mass (1/Y) S ↔ t*Y ≤ S.card := by
  rw [mass,one_div,inv_mul_eq_div,le_div_iff₀ hY]

theorem mass_le (hY : 0 < Y) {S : Finset α} : mass (1/Y) S ≤ t ↔ (S.card : ℝ) ≤ t*Y := by
  rw [mass,one_div,inv_mul_eq_div,div_le_iff₀ hY]

variable [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
theorem Positions.mass_bound (h : Positions E X P Y Q) :
    mass (1/Y) (univ : Finset α) ≤ 2 :=
  (mass_le h.ypos).mpr (h.card_bound _)

theorem Positions.bounds (h : Positions E X P Y Q) (hs : Balanced E) (hP : 0 < P.card) :
    Bounds (1/Y) (kernel Y P E) := by
  have hY := h.ypos
  refine ⟨by positivity,fun _ _ => by unfold kernel; positivity,?_,?_⟩
  · intro x y
    rw [kernel,kernel,hs.card x y]
  intro x
  rw [kernel_degree hY,div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast h.labelling.row_le univ x

theorem support_link (hY : 0 < Y) (hP : 0 < P.card)
    (h : Design (1/Y) (kernel Y P E) U W V t d σ β)
    (hle : F ≤ E) (x y : α) (hp : 0 < kernel Y P F x y) :
    Link F (V 4) x y := by
  have hs := h.support x y (hp.trans_le (kernel_mono hY.le hle P x y))
  exact ⟨hs.1,hs.2,(kernel_pos hY hP).mp hp⟩

theorem design_reaches (hY : 0 < Y) (hP : 0 < P.card) (hβ : 0 < β)
    (h : Design (1/Y) (kernel Y P E) U W V t d σ β) :
    Lift.Reaches E (V 4) U (σ * Y) := by
  intro S hS T hT hs ht
  obtain ⟨a,ha,b,c,r,e,he,h1,h2,h3,h4⟩ := exists_path h.bounds
    (hβ.trans_le (h.paths S hS T hT ((mass_ge hY).mpr hs) ((mass_ge hY).mpr ht)))
  have hl := support_link hY hP h (F := E) le_rfl
  exact ⟨a,ha,b,c,r,e,he,hl _ _ h1,hl _ _ h2,hl _ _ h3,hl _ _ h4⟩

theorem design_minimum (hY : 0 < Y) (hP : 0 < P.card)
    (h : Design (1/Y) (kernel Y P E) U W V t d σ β) (x : α) (hx : x ∈ V 4) :
    d * (P.card : ℝ)^2 ≤ (row E (V 4) x).card := by
  have hm := h.minimum hx
  rwa [kernel_degree hY, le_div_iff₀ (by positivity)] at hm

end
end Chowla.Lift
end

-- Chowla.Lift.Starts
/-! # Counting possible starting labels by two-step walks -/

noncomputable section

namespace Chowla.Lift

open Finset Chowla.Paths Chowla.Clusters
noncomputable section

/-- Reindex a finite incidence count by the second coordinate. -/
theorem sum_card_incidence {ι κ : Type*} [DecidableEq κ]
    (I : Finset ι) (J : Finset κ) (f : ι → Finset κ) (h : ∀ i ∈ I, f i ⊆ J) :
    ∑ i ∈ I, ((f i).card : ℝ) =
      ∑ j ∈ J, ((I.filter fun i => j ∈ f i).card : ℝ) := by
  calc
    _ = ∑ i ∈ I, ∑ j ∈ J, if j ∈ f i then (1:ℝ) else 0 := by
      refine sum_congr rfl fun i hi => ?_
      rw [← sum_filter, show (J.filter fun j => j ∈ f i) = f i by
        ext j; simp [and_iff_right_of_imp (show j ∈ f i → j ∈ J from fun hj => h i hi hj)]]
      simp
    _ = _ := by rw [sum_comm]; simp

variable {α : Type*} [Fintype α] [DecidableEq α] (F : Frame α)
  {E : Edges α} {Y σ t : ℝ} {U : Finset α}

def adjacent (E : Edges α) (z : Pt α) : Finset (Pt α) :=
  F.pool.filter (fun a => (z.2,a.2) ∈ E z.1 a.1)

omit [DecidableEq α] in
@[simp] theorem mem_adjacent {a z : Pt α} :
    a ∈ adjacent F E z ↔ a.2 ∈ F.P ∧ (z.2,a.2) ∈ E z.1 a.1 := by
  simp [adjacent]

omit [DecidableEq α] in
theorem adj_unique (he : F.Respects E) {a b z : Pt α}
    (ha : a ∈ adjacent F E z) (hb : b ∈ adjacent F E z) (h : a.2 = b.2) : a = b := by
  have ha' := ((mem_adjacent F).mp ha).2
  rw [h] at ha'
  exact Prod.ext ((F.labelling he).target ha' ((mem_adjacent F).mp hb).2) h

omit [DecidableEq α] in
theorem adj_bound (he : F.Respects E) (z : Pt α) : (adjacent F E z).card ≤ F.P.card := by
  apply card_le_card_of_injOn Prod.snd
  · exact fun _ ha => ((mem_adjacent F).mp ha).1
  exact fun _ ha _ hb h => adj_unique F he ha hb h

theorem row_le_adjacent (he : F.Respects E) (u : α) (S : Finset α) :
    (row E S u).card ≤ ∑ r ∈ F.P, (adjacent F E (u,r)).card := by
  have hp : Set.MapsTo (fun z : State α => z.2.1) (row E S u) F.P := by
    rintro ⟨y,p,q⟩ hy
    exact (he (mem_row.mp hy).2).1
  rw [card_eq_sum_card_fiberwise hp]
  refine sum_le_sum fun r _ => ?_
  apply card_le_card_of_injOn (fun z => (z.1,z.2.2))
  · rintro ⟨y,p,q⟩ hy
    obtain ⟨hy,hp⟩ := mem_filter.mp hy
    change p = r at hp
    subst p
    have h := (mem_row.mp hy).2
    exact (mem_adjacent F).mpr ⟨(he h).2.1,h⟩
  rintro ⟨y,p,q⟩ hy ⟨z,p',q'⟩ hz heq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
  have he1 : p = r := (mem_filter.mp hy).2
  have he2 : p' = r := (mem_filter.mp hz).2
  rw [he1,he2]

def pairs (E : Edges α) (z : Pt α) : Finset (Pt α × Pt α) := (adjacent F E z).offDiag

omit [DecidableEq α] in
theorem pairs_sq (he : F.Respects E) (z : Pt α) :
    ((adjacent F E z).card : ℝ)^2 ≤ ((pairs F E z).card : ℝ) + F.N := by
  have h : (adjacent F E z).card^2 ≤ (pairs F E z).card + F.P.card := by
    rw [pairs,offDiag_card,sq]
    exact (Nat.sub_add_cancel (Nat.le_mul_self _)).symm.le.trans
      (Nat.add_le_add_left (adj_bound F he z) _)
  unfold Frame.N
  exact_mod_cast h

theorem pairs_lower (he : F.Respects E) (hN : 0 < F.N)
    (ht : 0 ≤ t) (u : α) (S : Finset α)
    (hu : t * F.N^2 ≤ (row E S u).card) :
    t^2 * F.N^3 ≤ (∑ r ∈ F.P, ((pairs F E (u,r)).card : ℝ)) + F.N^2 := by
  let D := fun r => ((adjacent F E (u,r)).card : ℝ)
  have hle : t * F.N^2 ≤ ∑ r ∈ F.P, D r := hu.trans
    (by dsimp [D]; exact_mod_cast row_le_adjacent F he u S)
  have hcs : (∑ r ∈ F.P, D r)^2 ≤ F.N * (∑ r ∈ F.P, (D r)^2) := by
    simpa [avg,mass,Frame.N] using avg_sq_le 1 F.P D
  apply le_of_mul_le_mul_left _ hN
  calc
    _ = (t * F.N^2)^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hle 2
    _ ≤ _ := hcs
    _ ≤ F.N * (∑ r ∈ F.P, (((pairs F E (u,r)).card : ℝ) + F.N)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => pairs_sq F he _) hN.le
    _ = _ := by simp [sum_add_distrib, Frame.N, sq]

def pairPool : Finset (Pt α × Pt α) :=
  F.pool.biUnion (fun a => (F.window (1/5) (F.loc a)).image (Prod.mk a))

theorem pairPool_bound : (pairPool F).card ≤ Fintype.card α * F.P.card^2 := by
  have hw : Clusters.width (1/5) ≤ 1 := by
    unfold Clusters.width
    have h : ⌊2 * ((1:ℝ)/5)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
    rw [h]
  apply (card_biUnion_le).trans
  calc
    _ ≤ ∑ _ ∈ F.pool, F.P.card := by
      refine sum_le_sum fun a _ => card_image_le.trans ((F.card_window _ _).trans ?_)
      simpa using Nat.mul_le_mul_right F.P.card hw
    _ = _ := by simp [sq,mul_assoc]

theorem pairs_subset (he : F.Respects E) (z : Pt α) : pairs F E z ⊆ pairPool F := by
  rintro ⟨a,b⟩ hab
  obtain ⟨ha,hb,_⟩ := mem_offDiag.mp hab
  obtain ⟨hpa,ha⟩ := (mem_adjacent F).mp ha
  obtain ⟨hpb,hb⟩ := (mem_adjacent F).mp hb
  refine mem_biUnion.mpr ⟨a,(F.mem_pool).mpr hpa,mem_image_of_mem (Prod.mk a)
    ((F.mem_window).mpr ⟨hpb,?_⟩)⟩
  apply (abs_sub_le _ (F.loc z) _).trans
  exact (add_le_add (F.symm (he hb).2.2).1 (he ha).2.2.1).trans (le_of_eq (by ring))

theorem common_cluster (he : F.Respects E) (hs : F.Small (1/10))
    (Z : Finset (Pt α)) (ab : Pt α × Pt α) :
    F.Cluster (F.grow (1/10)) (Z.filter fun z => ab ∈ pairs F E z) := by
  let S := Z.filter fun z => ab ∈ pairs F E z
  have rel (z) (hz : z ∈ S) := mem_offDiag.mp (mem_filter.mp hz).2
  refine ⟨fun z hz => (he ((mem_adjacent F).mp (rel z hz).1).2).1,?_⟩
  intro u hu v hv
  obtain ⟨ua,ub,hne⟩ := rel u hu
  obtain ⟨va,vb,_⟩ := rel v hv
  have hdiff : ab.1.2 ≠ ab.2.2 := fun h => hne (adj_unique F he ua ub h)
  have ha := he ((mem_adjacent F).mp ua).2
  have hb := he ((mem_adjacent F).mp ub).2
  have hc := he ((mem_adjacent F).mp va).2
  have hd := he ((mem_adjacent F).mp vb).2
  exact F.common (u := u) (v := v) (a := ab.1) (b := ab.2) hs (by norm_num)
    ha.1 hc.1 ha.2.1 hb.2.1 hdiff ha.2.2 hc.2.2 hb.2.2 hd.2.2

theorem rare_pairs (he : F.Respects E) (hs : F.Small (1/10))
    (hY : (Fintype.card α : ℝ) ≤ 2 * Y) (hσ : 0 ≤ σ)
    (Z : Finset (Pt α))
    (hz : ∀ z ∈ Z, ¬ F.reached z.2 (F.grow (1/10)) (σ*F.N) z.1) :
    ∑ z ∈ Z, ((pairs F E z).card : ℝ) ≤ 2 * σ * Y * F.N^3 := by
  have hN : 0 ≤ F.N := Nat.cast_nonneg _
  rw [sum_card_incidence Z (pairPool F) (pairs F E) (fun z _ => pairs_subset F he z)]
  calc
    _ ≤ ∑ _ ∈ pairPool F, σ*F.N := by
      refine sum_le_sum fun ab _ => ?_
      by_contra! h
      obtain ⟨z,hz'⟩ := card_pos.mp (Nat.cast_pos.mp ((mul_nonneg hσ hN).trans_lt h))
      exact hz z (mem_filter.mp hz').1 ⟨_,common_cluster F he hs Z ab,hz',h.le⟩
    _ = ((pairPool F).card : ℝ) * (σ * F.N) := by simp
    _ ≤ (2 * Y * F.N^2) * (σ * F.N) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hσ hN)
      exact (Nat.cast_le.mpr (pairPool_bound F)).trans
        (by push_cast; exact mul_le_mul_of_nonneg_right hY (sq_nonneg _))
    _ = _ := by ring

open scoped Classical

def seeds (U : Finset α) (σ : ℝ) (r : ℕ) : Finset α :=
  U.filter fun u => F.reached r (F.grow (1/10)) (σ*F.N) u

def available (U : Finset α) (σ Y : ℝ) : Finset ℕ :=
  F.P.filter fun r => 4 * σ * Y ≤ ((seeds F U σ r).card : ℝ)

omit [Fintype α] [DecidableEq α] in
theorem seeds_sum (U : Finset α) (σ : ℝ) :
    (( (U ×ˢ F.P).filter fun z => F.reached z.2 (F.grow (1/10)) (σ*F.N) z.1).card : ℝ) =
      ∑ r ∈ F.P, ((seeds F U σ r).card : ℝ) := by
  simp only [seeds,card_filter,sum_product,Nat.cast_sum]
  rw [sum_comm]

omit [Fintype α] [DecidableEq α] in
theorem seeds_upper (hY : 0 ≤ Y) (hu : (U.card : ℝ) ≤ 2*Y) (hσ : 0 ≤ σ) :
    ∑ r ∈ F.P, ((seeds F U σ r).card : ℝ) ≤
      2*Y*((available F U σ Y).card : ℝ) + 4*σ*Y*F.N := by
  let f := fun r => ((seeds F U σ r).card : ℝ)
  let s := available F U σ Y
  rw [← sum_filter_add_sum_filter_not F.P (fun r => r ∈ s) f]
  apply add_le_add
  · have hs : s ⊆ F.P := filter_subset _ _
    have h : (F.P.filter fun r => r ∈ s) = s := by
      ext r; simp [and_iff_right_of_imp (show r ∈ s → r ∈ F.P from fun hr => hs hr)]
    rw [h]
    exact (sum_le_sum (g := fun _ => 2*Y) (fun r _ =>
      (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans hu)).trans
        (le_of_eq (by simp [s,mul_comm]))
  · calc
      _ ≤ ∑ _ ∈ F.P.filter (fun r => r ∉ s), 4*σ*Y := by
        refine sum_le_sum fun r hr => ?_
        obtain ⟨hp,hn⟩ := mem_filter.mp hr
        exact le_of_not_ge (fun h => hn (mem_filter.mpr ⟨hp,h⟩))
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,mul_comm]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)

theorem total_lower (he : F.Respects E) (hN : 0 < F.N)
    (hU : t*Y ≤ U.card) (hu : (U.card : ℝ) ≤ 2*Y) (ht : 0 ≤ t)
    (W : Finset α) (hdeg : ∀ u ∈ U, t * F.N^2 ≤ (row E W u).card) :
    t^3 * Y * F.N^3 ≤
      (∑ z ∈ U ×ˢ F.P, ((pairs F E z).card : ℝ)) + 2*Y*F.N^2 := by
  rw [sum_product]
  calc
    _ = t*Y * (t^2*F.N^3) := by ring
    _ ≤ (U.card : ℝ) * (t^2*F.N^3) := mul_le_mul_of_nonneg_right hU (by positivity)
    _ = ∑ _ ∈ U, t^2 * F.N^3 := by simp
    _ ≤ ∑ u ∈ U, ((∑ r ∈ F.P, ((pairs F E (u,r)).card : ℝ)) + F.N^2) :=
      sum_le_sum fun u h => pairs_lower F he hN ht u W (hdeg u h)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hu (sq_nonneg _))

theorem total_upper (he : F.Respects E) (hs : F.Small (1/10))
    (hY : (Fintype.card α : ℝ) ≤ 2 * Y) (hσ : 0 ≤ σ) (U : Finset α) :
    ∑ z ∈ U ×ˢ F.P, ((pairs F E z).card : ℝ) ≤
      (2 * Y * ((available F U σ Y).card : ℝ) + 4 * σ * Y * F.N) * F.N^2 +
        2 * σ * Y * F.N^3 := by
  let good := fun z : Pt α => F.reached z.2 (F.grow (1/10)) (σ * F.N) z.1
  have hY0 : 0 ≤ Y := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card α)]
  have hu : (U.card : ℝ) ≤ 2*Y := (Nat.cast_le.mpr (card_le_univ U)).trans hY
  rw [← sum_filter_add_sum_filter_not (U ×ˢ F.P) good]
  apply add_le_add _ (rare_pairs F he hs hY hσ _ (fun z hz => (mem_filter.mp hz).2))
  calc
    _ ≤ ∑ _ ∈ (U ×ˢ F.P).filter good, F.N^2 := by
      apply sum_le_sum
      intro z _
      have h : (pairs F E z).card ≤ F.P.card^2 := by
        rw [pairs,offDiag_card,sq]
        exact (Nat.sub_le _ _).trans (Nat.mul_le_mul (adj_bound F he _) (adj_bound F he _))
      unfold Frame.N
      exact_mod_cast h
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul, seeds_sum F]
      exact mul_le_mul_of_nonneg_right (seeds_upper F hY0 hu hσ) (sq_nonneg _)

/-- The labels from which one may start at at least 4σY vertices.
The loss t³/4 is measured against the current, already pruned, graph. -/
theorem many_starts (he : F.Respects E) (hs : F.Small (1/10))
    (hY : (Fintype.card α : ℝ) ≤ 2 * Y) (hY0 : 0 < Y)
    (hN : 0 < F.N) (hσ : 0 ≤ σ) (ht : 0 ≤ t) (hU : t*Y ≤ U.card)
    (W : Finset α) (hdeg : ∀ u ∈ U, t * F.N^2 ≤ (row E W u).card)
    (hsmall : 24 * σ ≤ t^3) (hlarge : 8 ≤ t^3 * F.N) :
    (t^3/4)*F.N ≤ ((available F U σ Y).card : ℝ) := by
  have hu : (U.card : ℝ) ≤ 2*Y := (Nat.cast_le.mpr (card_le_univ U)).trans hY
  have hlo := total_lower F he hN hU hu ht W hdeg
  have hhi := total_upper F he hs hY hσ U
  have h1 := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ Y * F.N^3 by positivity)
  have h2 := mul_le_mul_of_nonneg_right hlarge (show 0 ≤ Y * F.N^2 by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < Y * F.N^2 by positivity)
  linarith only [hlo,hhi,h1,h2]

end
end Chowla.Lift
end

-- Chowla.Lift.Arcs
/-! # Deleting a labelled exceptional set in both directions -/

noncomputable section

namespace Chowla.Lift

open Finset Chowla.Paths Chowla.Clusters
noncomputable section

variable {α : Type*} [DecidableEq α] {E : Edges α} {D : Finset (Arc α)}
  {p q : ℕ} {x y : α}

def flip (e : Arc α) : Arc α := (e.2.1,e.1,e.2.2.2,e.2.2.1)

/-- Symmetric deletion, retaining exactly the pairs which pass both tests. -/
def remove (E : Edges α) (D : Finset (Arc α)) : Edges α :=
  fun x y => (E x y).filter fun pq => (x,y,pq) ∉ D ∧ (y,x,pq.2,pq.1) ∉ D

@[simp] theorem mem_remove :
    (p,q) ∈ remove E D x y ↔ (p,q) ∈ E x y ∧ (x,y,p,q) ∉ D ∧ (y,x,q,p) ∉ D :=
  mem_filter

theorem remove_le (E : Edges α) (D : Finset (Arc α)) : remove E D ≤ E :=
  fun _ _ => filter_subset _ _

theorem Balanced.remove (h : Balanced E) (D : Finset (Arc α)) : Balanced (remove E D) := by
  intro x y p q hp
  obtain ⟨hh,h1,h2⟩ := mem_remove.mp hp
  exact mem_remove.mpr ⟨h hh,h2,h1⟩

variable [Fintype α]

def arcs (E : Edges α) : Finset (Arc α) :=
  univ.biUnion (fun x => (row E univ x).image (Prod.mk x))

@[simp] theorem mem_arcs : (x,y,p,q) ∈ arcs E ↔ (p,q) ∈ E x y := by
  simp [arcs]

theorem card_arcs (E : Edges α) : ((arcs E).card : ℝ) = countEdges E univ univ := by
  rw [arcs,card_biUnion,count_rows,Nat.cast_sum]
  · exact sum_congr rfl fun _ _ =>
      congrArg Nat.cast (card_image_of_injective _ (Prod.mk_right_injective _))
  intro i _ j _ hij
  refine disjoint_left.mpr ?_
  intro z hi hj
  obtain ⟨u,_,rfl⟩ := mem_image.mp hi
  obtain ⟨v,_,he⟩ := mem_image.mp hj
  exact hij (congrArg Prod.fst he.symm)

theorem remove_cost (E : Edges α) (D : Finset (Arc α)) :
    countEdges E univ univ - countEdges (remove E D) univ univ ≤ 2 * (D.card : ℝ) := by
  have hsub : arcs E ⊆ arcs (remove E D) ∪ (D ∪ D.image flip) := by
    rintro ⟨x,y,p,q⟩ hp
    by_cases h : (x,y,p,q) ∈ D
    · exact mem_union_right _ (mem_union_left _ h)
    by_cases h' : (y,x,q,p) ∈ D
    · exact mem_union_right _ (mem_union_right _ (mem_image_of_mem flip h'))
    exact mem_union_left _ (mem_arcs.mpr (mem_remove.mpr ⟨mem_arcs.mp hp,h,h'⟩))
  have hle := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add le_rfl ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le))))
  rw [← card_arcs,← card_arcs,sub_le_iff_le_add',two_mul]
  exact_mod_cast hle

theorem remove_edges {Y : ℝ} {P : Finset ℕ} (hY : 0 < Y) (hP : 0 < P.card)
    (E : Edges α) (D : Finset (Arc α)) :
    edges (1/Y) (kernel Y P E) univ univ -
      edges (1/Y) (kernel Y P (remove E D)) univ univ ≤
        2 * (D.card : ℝ) / (Y * (P.card : ℝ)^2) := by
  rw [kernel_edges hY,kernel_edges hY,← sub_div]
  exact div_le_div_of_nonneg_right (remove_cost E D) (by positivity)

end
end Chowla.Lift
end
