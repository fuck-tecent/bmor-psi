import Mathlib

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Paths.Kernel
/-! # Finite kernels for the four-step path lemma

Every vertex has mass `w`. Integrating a kernel with respect to
that mass allows multiple edges with no integrality constraint on their weights.
-/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} {w : ℝ} {s t : Finset α} {f g : α → ℝ}

def avg (w : ℝ) (s : Finset α) (f : α → ℝ) : ℝ := w * ∑ x ∈ s, f x

def mass (w : ℝ) (s : Finset α) : ℝ := w * (s.card : ℝ)

theorem avg_congr (h : ∀ x ∈ s, f x = g x) : avg w s f = avg w s g := by
  rw [avg, avg, sum_congr rfl h]

theorem avg_le (hw : 0 ≤ w) (h : ∀ x ∈ s, f x ≤ g x) :
    avg w s f ≤ avg w s g := mul_le_mul_of_nonneg_left (sum_le_sum h) hw

theorem avg_nonneg (hw : 0 ≤ w) (h : ∀ x ∈ s, 0 ≤ f x) :
    0 ≤ avg w s f := mul_nonneg hw (sum_nonneg h)

theorem avg_mono (hw : 0 ≤ w) (hst : s ⊆ t) (hf : ∀ x ∈ t, 0 ≤ f x) :
    avg w s f ≤ avg w t f :=
  mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hst fun i hi _ => hf i hi) hw

@[simp] theorem avg_const (w : ℝ) (s : Finset α) (a : ℝ) :
    avg w s (fun _ => a) = mass w s * a := by
  simp [avg, mass, mul_assoc]

@[simp] theorem avg_empty (w : ℝ) (f : α → ℝ) : avg w ∅ f = 0 := by simp [avg]

theorem avg_add (w : ℝ) (s : Finset α) (f g : α → ℝ) :
    avg w s (fun x => f x + g x) = avg w s f + avg w s g := by
  simp only [avg, sum_add_distrib, mul_add]

theorem avg_sub (w : ℝ) (s : Finset α) (f g : α → ℝ) :
    avg w s (fun x => f x - g x) = avg w s f - avg w s g := by
  simp only [avg, sum_sub_distrib, mul_sub]

theorem avg_mul (w : ℝ) (s : Finset α) (f : α → ℝ) (a : ℝ) :
    avg w s (fun x => f x * a) = avg w s f * a := by
  rw [avg, avg, ← sum_mul, mul_assoc]

theorem mul_avg (w : ℝ) (s : Finset α) (a : ℝ) (f : α → ℝ) :
    avg w s (fun x => a * f x) = a * avg w s f := by
  rw [avg, avg, ← Finset.mul_sum, mul_left_comm]

theorem avg_comm {β : Type*} (w : ℝ) (s : Finset α) (t : Finset β) (f : α → β → ℝ) :
    avg w s (fun x => avg w t (f x)) = avg w t (fun y => avg w s (fun x => f x y)) := by
  simp only [avg, ← Finset.mul_sum]
  rw [sum_comm]

theorem avg_sum {β : Type*} (w : ℝ) (s : Finset α) (t : Finset β) (f : α → β → ℝ) :
    avg w s (fun x => ∑ i ∈ t, f x i) = ∑ i ∈ t, avg w s (fun x => f x i) := by
  rw [avg, sum_comm, Finset.mul_sum]; rfl

theorem avg_cauchy {r : α → ℝ} (hf : ∀ x ∈ s, 0 ≤ f x) (hg : ∀ x ∈ s, 0 ≤ g x)
    (h : ∀ x ∈ s, r x ^ 2 ≤ f x * g x) :
    avg w s r ^ 2 ≤ avg w s f * avg w s g := by
  unfold avg
  rw [mul_pow, mul_mul_mul_comm w _ w, ← sq]
  exact mul_le_mul_of_nonneg_left (sum_sq_le_sum_mul_sum_of_sq_le_mul s hf hg h) (sq_nonneg _)

theorem avg_sq_le (w : ℝ) (s : Finset α) (f : α → ℝ) :
    avg w s f ^ 2 ≤ mass w s * avg w s (fun x => f x ^ 2) := by
  simpa using (avg_cauchy (w := w) (s := s) (f := fun _ => 1) (g := fun x => f x ^ 2)
    (r := f) (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun _ _ => by simp))

theorem avg_exists_pos (hw : 0 ≤ w) (h : 0 < avg w s f) : ∃ x ∈ s, 0 < f x := by
  by_contra! hn
  have := avg_le (g := fun _ => 0) hw hn
  simp only [avg_const, mul_zero] at this
  exact h.not_ge this

theorem avg_le_mass (hw : 0 ≤ w) (h : ∀ x ∈ s, f x ≤ 1) :
    avg w s f ≤ mass w s := by
  simpa using (avg_le (g := fun _ => 1) hw h)

theorem mass_nonneg (hw : 0 ≤ w) (s : Finset α) : 0 ≤ mass w s :=
  mul_nonneg hw (Nat.cast_nonneg _)

theorem mass_mono (hw : 0 ≤ w) (hst : s ⊆ t) : mass w s ≤ mass w t :=
  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hst)) hw

section DecEq

variable [DecidableEq α]

theorem avg_insert {x : α} (hx : x ∉ s) (w : ℝ) (f : α → ℝ) :
    avg w (insert x s) f = w * f x + avg w s f := by
  rw [avg, avg, sum_insert hx, mul_add]

theorem mass_insert {x : α} (hx : x ∉ s) (w : ℝ) :
    mass w (insert x s) = w + mass w s := by
  simp only [mass, card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one]
  ring

theorem avg_sdiff (hst : s ⊆ t) (w : ℝ) (f : α → ℝ) :
    avg w (t \ s) f + avg w s f = avg w t f := by
  unfold avg; rw [← mul_add, sum_sdiff hst]

theorem mass_sdiff (hst : s ⊆ t) (w : ℝ) :
    mass w (t \ s) + mass w s = mass w t := by
  simpa using avg_sdiff hst w (fun _ => 1)

omit [DecidableEq α] in
theorem avg_filter {p : α → Prop} [DecidablePred p] (w : ℝ) (s : Finset α) (f : α → ℝ) :
    avg w (s.filter p) f = avg w s (fun i => if p i then f i else 0) := by
  rw [avg, avg, sum_filter]

end DecEq

variable {T T' : α → α → ℝ}

/-- Weighted row degree. -/
def deg (w : ℝ) (T : α → α → ℝ) (x : α) (s : Finset α) : ℝ := avg w s (T x)

/-- Normalized directed edge count. -/
def edges (w : ℝ) (T : α → α → ℝ) (s t : Finset α) : ℝ :=
  avg w s (fun x => deg w T x t)

theorem edges_swap (sym : ∀ x y, T x y = T y x) (w : ℝ) (s t : Finset α) :
    edges w T s t = edges w T t s := by
  unfold edges deg
  rw [avg_comm w s t T]
  exact avg_congr fun y _ => avg_congr fun x _ => sym x y

theorem edges_le (hw : 0 ≤ w) (hle : ∀ x ∈ s, ∀ y ∈ t, T x y ≤ T' x y) :
    edges w T s t ≤ edges w T' s t :=
  avg_le hw (fun x hx => avg_le hw (hle x hx))

variable [Fintype α]

/-- Kernel of a finite, symmetric, substochastic walk. -/
structure Bounds (w : ℝ) (T : α → α → ℝ) : Prop where
  hw : 0 ≤ w
  nonneg : ∀ x y, 0 ≤ T x y
  symm : ∀ x y, T x y = T y x
  row : ∀ x, deg w T x univ ≤ 1

theorem Bounds.deg_nn (h : Bounds w T) (x : α) (s : Finset α) : 0 ≤ deg w T x s :=
  avg_nonneg h.hw fun _ _ => h.nonneg _ _

theorem Bounds.deg_mono (h : Bounds w T) (x : α) (hst : s ⊆ t) :
    deg w T x s ≤ deg w T x t := avg_mono h.hw hst fun _ _ => h.nonneg _ _

theorem Bounds.deg_le (h : Bounds w T) (x : α) (s : Finset α) : deg w T x s ≤ 1 :=
  (h.deg_mono x (subset_univ s)).trans (h.row x)

theorem Bounds.edges_nn (h : Bounds w T) (s t : Finset α) : 0 ≤ edges w T s t :=
  avg_nonneg h.hw fun x _ => h.deg_nn x t

theorem Bounds.edges_mass (h : Bounds w T) (s t : Finset α) : edges w T s t ≤ mass w s :=
  avg_le_mass h.hw fun x _ => h.deg_le x t

theorem Bounds.edges_mono (h : Bounds w T) {s' t' : Finset α} (hs : s ⊆ s') (ht : t ⊆ t') :
    edges w T s t ≤ edges w T s' t' :=
  (avg_le h.hw (fun x _ => h.deg_mono x ht)).trans
    (avg_mono h.hw hs fun x _ => h.deg_nn x t')

/-- Application of a finite kernel. -/
def step (w : ℝ) (T : α → α → ℝ) (f : α → ℝ) (x : α) : ℝ :=
  avg w univ (fun y => T x y * f y)

/-- Kernel of the two-step walk. -/
def two (w : ℝ) (T : α → α → ℝ) (x y : α) : ℝ :=
  avg w univ (fun z => T x z * T y z)

/-- Four-step mass, split at its middle vertex. -/
def quad (w : ℝ) (T : α → α → ℝ) (s t : Finset α) : ℝ :=
  avg w univ (fun x => deg w (two w T) x s * deg w (two w T) x t)

theorem two_symm (w : ℝ) (T : α → α → ℝ) (x y : α) :
    two w T x y = two w T y x := avg_congr fun _ _ => mul_comm _ _

theorem deg_two (h : Bounds w T) (x : α) (s : Finset α) :
    deg w (two w T) x s = step w T (fun z => deg w T z s) x := by
  unfold deg two step
  rw [avg_comm w s univ (fun y z => T x z * T y z)]
  exact avg_congr fun z _ => (avg_congr fun y _ =>
    congrArg (T x z * ·) (h.symm y z)).trans (mul_avg _ _ _ _)

theorem Bounds.two (h : Bounds w T) : Bounds w (two w T) where
  hw := h.hw
  symm := two_symm _ _
  nonneg x y := avg_nonneg h.hw fun z _ => mul_nonneg (h.nonneg x z) (h.nonneg y z)
  row x := by
    rw [deg_two h]
    refine le_trans ?_ (h.row x)
    exact avg_le h.hw fun z _ => mul_le_of_le_one_right (h.nonneg x z) (h.row z)

theorem step_sum (h : Bounds w T) (f : α → ℝ) :
    avg w univ (step w T f) = avg w univ (fun x => deg w T x univ * f x) := by
  unfold step deg
  rw [avg_comm w univ univ (fun x y => T x y * f y)]
  exact avg_congr fun y _ => (avg_congr fun x _ =>
    congrArg (· * f y) (h.symm x y)).trans (avg_mul _ _ _ _)

end Chowla.Paths
end
end

-- Chowla.Paths.Loss
/-! # Stability of the four-step mass under edge deletion -/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} [Fintype α] {w : ℝ} {T T' : α → α → ℝ}
  {s t : Finset α}

theorem two_le (h : Bounds w T) (h' : Bounds w T') (hle : ∀ x y, T' x y ≤ T x y) (x y : α) :
    two w T' x y ≤ two w T x y :=
  avg_le h.hw fun z _ => mul_le_mul (hle x z) (hle y z) (h'.nonneg y z) (h.nonneg x z)

theorem deg_loss (hw : 0 ≤ w) (hle : ∀ x y, T' x y ≤ T x y)
    (x : α) (s : Finset α) :
    deg w T x s - deg w T' x s ≤ deg w T x univ - deg w T' x univ := by
  unfold deg
  rw [← avg_sub, ← avg_sub]
  exact avg_mono hw (subset_univ s) fun y _ => sub_nonneg.mpr (hle x y)

theorem edges_two (h : Bounds w T) :
    edges w (two w T) univ univ =
      avg w univ (fun x => deg w T x univ * deg w T x univ) := by
  unfold edges
  simp_rw [deg_two h]
  exact step_sum h (fun x => deg w T x univ)

private theorem prod_loss {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b' ≤ b) (ha1 : a' ≤ 1)
    (hb1 : b ≤ 1) : a * b - a' * b' ≤ (a - a') + (b - b') := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb1),
    mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr ha1)]

theorem edges_two_loss (h : Bounds w T) (h' : Bounds w T') (hle : ∀ x y, T' x y ≤ T x y) :
    edges w (two w T) univ univ - edges w (two w T') univ univ ≤
      2 * (edges w T univ univ - edges w T' univ univ) := by
  rw [edges_two h, edges_two h']
  unfold edges
  rw [← avg_sub, ← avg_sub, two_mul, ← avg_add]
  apply avg_le h.hw
  intro x _
  have hd : deg w T' x univ ≤ deg w T x univ := avg_le h.hw fun y _ => hle x y
  exact prod_loss hd hd (h'.row x) (h.row x)

/-- Removing a directed mass of edges changes the four-step mass
between any two subsets by at most four times that mass. -/
theorem quad_loss (h : Bounds w T) (h' : Bounds w T') (hle : ∀ x y, T' x y ≤ T x y)
    (s t : Finset α) :
    quad w T s t - quad w T' s t ≤
      4 * (edges w T univ univ - edges w T' univ univ) := by
  have h2 := two_le h h' hle
  refine le_trans (b := 2 * (edges w (two w T) univ univ - edges w (two w T') univ univ)) ?_
    (by linarith [edges_two_loss h h' hle])
  unfold quad edges
  rw [← avg_sub, ← avg_sub, two_mul, ← avg_add]
  apply avg_le h.hw
  intro x _
  have hd (u : Finset α) : deg w (two w T') x u ≤ deg w (two w T) x u :=
    avg_le h.hw fun y _ => h2 x y
  exact (prod_loss (hd s) (hd t) (h'.two.deg_le x s) (h.two.deg_le x t)).trans
    (add_le_add (deg_loss h.hw h2 x s) (deg_loss h.hw h2 x t))

theorem pos_two (h : Bounds w T) {x y : α} (hp : 0 < two w T x y) :
    ∃ z, 0 < T x z ∧ 0 < T z y := by
  obtain ⟨z, _, hz⟩ := avg_exists_pos h.hw hp
  exact ⟨z, pos_of_mul_pos_left hz (h.nonneg y z), (h.symm y z) ▸
    pos_of_mul_pos_right hz (h.nonneg x z)⟩

/-- A positive four-step mass contains a walk, allowing repeated vertices. -/
theorem exists_path (h : Bounds w T) (hp : 0 < quad w T s t) :
    ∃ a ∈ s, ∃ b c d e, e ∈ t ∧ 0 < T a b ∧ 0 < T b c ∧ 0 < T c d ∧ 0 < T d e := by
  obtain ⟨c, _, hc⟩ := avg_exists_pos h.hw hp
  obtain ⟨a, ha, hac⟩ := avg_exists_pos h.hw
    (pos_of_mul_pos_left hc (h.two.deg_nn c t))
  obtain ⟨e, he, hce⟩ := avg_exists_pos h.hw
    (pos_of_mul_pos_right hc (h.two.deg_nn c s))
  rw [two_symm] at hac
  obtain ⟨b, hab, hbc⟩ := pos_two h hac
  obtain ⟨d, hcd, hde⟩ := pos_two h hce
  exact ⟨a, ha, b, c, d, e, he, hab, hbc, hcd, hde⟩

end Chowla.Paths
end
end

-- Chowla.Paths.Form
/-! # Finite bilinear forms and weighted eigenframes -/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} {w : ℝ} {s t : Finset α} {f g : α → ℝ}

def dot (w : ℝ) (s : Finset α) (f g : α → ℝ) : ℝ :=
  avg w s (fun x => f x * g x)

def form (w : ℝ) (T : α → α → ℝ) (s t : Finset α) (f g : α → ℝ) : ℝ :=
  avg w s (fun x => avg w t (fun y => T x y * (f x * g y)))

def total (w : ℝ) (T : α → α → ℝ) (s t : Finset α) : ℝ :=
  avg w s (fun x => avg w t (T x))

theorem dot_comm (w : ℝ) (s : Finset α) (f g : α → ℝ) :
    dot w s f g = dot w s g f := avg_congr fun _ _ => mul_comm _ _

theorem dot_sq (w : ℝ) (s : Finset α) (f : α → ℝ) :
    dot w s f f = avg w s (fun x => f x ^ 2) := by simp only [dot, sq]

theorem dot_nonneg (hw : 0 ≤ w) (s : Finset α) (f : α → ℝ) : 0 ≤ dot w s f f :=
  avg_nonneg hw fun _ _ => mul_self_nonneg _

theorem dot_cauchy (w : ℝ) (s : Finset α) (f g : α → ℝ) :
    dot w s f g ^ 2 ≤ dot w s f f * dot w s g g := by
  rw [dot_sq, dot_sq]
  exact avg_cauchy (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _) fun _ _ => (mul_pow ..).le

theorem total_eq_edges (w : ℝ) (T : α → α → ℝ) (s t : Finset α) :
    total w T s t = edges w T s t := rfl

theorem total_const (w : ℝ) (s t : Finset α) (b : ℝ) :
    total w (fun _ _ => b) s t = mass w s * (mass w t * b) := by
  simp only [total, avg_const]

theorem total_nonneg {T : α → α → ℝ} (hw : 0 ≤ w)
    (h : ∀ x ∈ s, ∀ y ∈ t, 0 ≤ T x y) : 0 ≤ total w T s t :=
  avg_nonneg hw fun x hx => avg_nonneg hw (h x hx)

theorem total_add (w : ℝ) (s t : Finset α) (T R : α → α → ℝ) :
    total w (fun x y => T x y + R x y) s t = total w T s t + total w R s t := by
  simp only [total, avg_add]

theorem total_sub (w : ℝ) (s t : Finset α) (T R : α → α → ℝ) :
    total w (fun x y => T x y - R x y) s t = total w T s t - total w R s t := by
  simp only [total, avg_sub]

theorem total_mul (w : ℝ) (s t : Finset α) (T : α → α → ℝ) (a : ℝ) :
    total w (fun x y => T x y * a) s t = total w T s t * a := by
  simp only [total, avg_mul]

theorem mul_total (w : ℝ) (s t : Finset α) (a : ℝ) (T : α → α → ℝ) :
    total w (fun x y => a * T x y) s t = a * total w T s t := by
  simp only [total, mul_avg]

theorem total_sum {β : Type*} (w : ℝ) (s t : Finset α) (u : Finset β)
    (F : α → α → β → ℝ) :
    total w (fun x y => ∑ i ∈ u, F x y i) s t =
      ∑ i ∈ u, total w (fun x y => F x y i) s t := by
  simp only [total, avg_sum]

theorem total_cauchy {T F G : α → α → ℝ} (hw : 0 ≤ w)
    (hf : ∀ x ∈ s, ∀ y ∈ t, 0 ≤ F x y) (hg : ∀ x ∈ s, ∀ y ∈ t, 0 ≤ G x y)
    (ht : ∀ x ∈ s, ∀ y ∈ t, T x y ^ 2 ≤ F x y * G x y) :
    total w T s t ^ 2 ≤ total w F s t * total w G s t :=
  avg_cauchy (fun x hx => avg_nonneg hw (hf x hx)) (fun x hx => avg_nonneg hw (hg x hx))
    (fun x hx => avg_cauchy (hf x hx) (hg x hx) (ht x hx))

theorem total_prod (w : ℝ) (s t : Finset α) (f g : α → ℝ) :
    total w (fun x y => f x * g y) s t = avg w s f * avg w t g := by
  simp only [total, mul_avg, avg_mul]

theorem total_congr {T R : α → α → ℝ} (he : ∀ x ∈ s, ∀ y ∈ t, T x y = R x y) :
    total w T s t = total w R s t := avg_congr fun x hx => avg_congr (he x hx)

theorem form_const (w : ℝ) (s t : Finset α) (f g : α → ℝ) (a : ℝ) :
    form w (fun _ _ => a) s t f g = a * (avg w s f * avg w t g) := by
  change total w (fun x y => a * (f x * g y)) s t = _
  rw [mul_total, total_prod]

theorem form_sub (w : ℝ) (s t : Finset α) (f g : α → ℝ) (T R : α → α → ℝ) :
    form w (fun x y => T x y - R x y) s t f g = form w T s t f g - form w R s t f g := by
  simp only [form, sub_mul, avg_sub]

theorem form_ones (w : ℝ) (s t : Finset α) (T : α → α → ℝ) :
    form w T s t (fun _ => 1) (fun _ => 1) = edges w T s t := by
  simp only [form, mul_one, edges, deg]

variable [Fintype α] {T : α → α → ℝ}

theorem form_step (w : ℝ) (T : α → α → ℝ) (f g : α → ℝ) :
    form w T univ univ f g = dot w univ f (step w T g) := by
  unfold form dot step
  apply avg_congr
  intro x _
  rw [← mul_avg]
  exact avg_congr fun _ _ => mul_left_comm _ _ _

def diag (e : α → α → ℝ) (c : α → ℝ) (x y : α) : ℝ :=
  ∑ i, c i * (e i x * e i y)

theorem diag_symm (e : α → α → ℝ) (c : α → ℝ) (x y : α) :
    diag e c x y = diag e c y x := by
  exact sum_congr rfl fun i _ => congrArg (c i * ·) (mul_comm _ _)

theorem form_diag (w : ℝ) (s t : Finset α) (f g : α → ℝ)
    (e : α → α → ℝ) (c : α → ℝ) :
    form w (diag e c) s t f g =
      ∑ i, c i * (dot w s (e i) f * dot w t (e i) g) := by
  simp only [form, diag, sum_mul, avg_sum]
  apply sum_congr rfl
  intro i _
  calc
    _ = total w (fun x y => c i * ((e i x * f x) * (e i y * g y))) s t :=
        total_congr fun _ _ _ _ => by ring
    _ = _ := by rw [mul_total, total_prod]; rfl

theorem total_diag_prod (w : ℝ) (s t : Finset α) (T e : α → α → ℝ) (c : α → ℝ) :
    total w (fun x y => T x y * diag e c x y) s t =
      ∑ i, c i * form w T s t (e i) (e i) := by
  simp only [diag, mul_sum, total_sum]
  apply sum_congr rfl
  intro i _
  calc
    _ = total w (fun x y => c i * (T x y * (e i x * e i y))) s t :=
      total_congr fun _ _ _ _ => mul_left_comm _ _ _
    _ = _ := by rw [mul_total]; rfl

variable [DecidableEq α]

/-- Weighted orthonormal basis of eigenfunctions. The frame is constructed
from a symmetric real matrix in the spectral theorem module. -/
structure Frame (w : ℝ) (T : α → α → ℝ) where
  e : α → α → ℝ
  val : α → ℝ
  orth : ∀ i j, dot w univ (e i) (e j) = if i = j then 1 else 0
  comp : ∀ x y, w * ∑ i, e i x * e i y = if x = y then 1 else 0
  eigen : ∀ i x, step w T (e i) x = val i * e i x

namespace Frame

variable (F : Frame w T)

theorem unit (i : α) : dot w univ (F.e i) (F.e i) = 1 := by
  simp [F.orth]

theorem coord (i : α) (f : α → ℝ) :
    form w T univ univ f (F.e i) = F.val i * dot w univ f (F.e i) := by
  rw [form_step]
  simp only [dot, F.eigen, mul_left_comm (f _) (F.val i), mul_avg]

theorem eig_form (i : α) : form w T univ univ (F.e i) (F.e i) = F.val i := by
  rw [F.coord, F.unit, mul_one]

theorem eig_diag (i : α) (c : α → ℝ) :
    form w (diag F.e c) univ univ (F.e i) (F.e i) = c i := by
  rw [form_diag]
  simp [F.orth]

theorem diag_sq (c : α → ℝ) :
    total w (fun x y => diag F.e c x y ^ 2) univ univ = ∑ i, c i ^ 2 := by
  simp only [sq, total_diag_prod, F.eig_diag]

theorem diag_trace (c : α → ℝ) :
    avg w univ (fun x => diag F.e c x x) = ∑ i, c i := by
  simp only [diag, avg_sum, mul_avg]
  exact sum_congr rfl fun i _ => by rw [show avg w univ (fun x => F.e i x * F.e i x) = 1 from F.unit i,
    mul_one]

theorem expand (f : α → ℝ) (x : α) :
    (∑ i, dot w univ (F.e i) f * F.e i x) = f x := by
  simp only [dot, avg, mul_assoc, sum_mul, ← Finset.mul_sum]
  rw [sum_comm, Finset.mul_sum]
  refine Eq.trans (b := ∑ y : α, (if y = x then 1 else 0 : ℝ) * f y) ?_ (by simp)
  apply sum_congr rfl
  intro y _
  rw [← F.comp, mul_assoc, sum_mul]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem parseval (f g : α → ℝ) :
    (∑ i, dot w univ (F.e i) f * dot w univ (F.e i) g) = dot w univ f g := by
  calc
    _ = ∑ i, avg w univ (fun x => (dot w univ (F.e i) f * F.e i x) * g x) := by
      apply sum_congr rfl
      intro i _
      simp only [mul_assoc, mul_avg]; rfl
    _ = _ := by
      rw [← avg_sum]
      simp only [← sum_mul, F.expand]; rfl

theorem two_eq :
    two w T = diag F.e (fun i => F.val i ^ 2) := by
  funext x y
  change dot w univ (T x) (T y) = _
  rw [← F.parseval]
  apply sum_congr rfl
  intro i _
  have h (z : α) : dot w univ (F.e i) (T z) = F.val i * F.e i z :=
    (dot_comm _ _ _ _).trans (F.eigen i z)
  rw [h, h]
  ring

end Frame

end Chowla.Paths
end
end

-- Chowla.Paths.Columns
/-! # Choosing a column with few bad pairs

These arguments work for an arbitrary relation on a finite weighted vertex set.
The two-step kernel counts common neighbours without requiring distinct vertices.
-/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} {w : ℝ} {D : α → α → ℝ}
  {A s t : Finset α}

/-- A zero-one relation, vanishing outside the specified set of rows. -/
structure Relation (D : α → α → ℝ) (A : Finset α) : Prop where
  symm : ∀ x y, D x y = D y x
  bits : ∀ x y, D x y = 0 ∨ D x y = 1
  support : ∀ x y, D x y = 1 → x ∈ A

theorem Relation.nonneg (hd : Relation D A) (x y : α) : 0 ≤ D x y := by
  rcases hd.bits x y with h | h <;> simp [h]

theorem Relation.le (hd : Relation D A) (x y : α) : D x y ≤ 1 := by
  rcases hd.bits x y with h | h <;> simp [h]

theorem Relation.deg_nn (hd : Relation D A) (hw : 0 ≤ w) (x : α) (s : Finset α) :
    0 ≤ deg w D x s := avg_nonneg hw fun y _ => hd.nonneg x y

theorem Relation.deg_mass (hd : Relation D A) (hw : 0 ≤ w) (x : α) (s : Finset α) :
    deg w D x s ≤ mass w s := avg_le_mass hw fun y _ => hd.le x y

variable [Fintype α]

def col (D : α → α → ℝ) (z : α) : Finset α := univ.filter fun x => D x z = 1

theorem col_subset (hd : Relation D A) (z : α) : col D z ⊆ A := by
  intro x hx
  exact hd.support x z (mem_filter.mp hx).2

theorem avg_col (hd : Relation D A) (w : ℝ) (z : α) (f : α → ℝ) :
    avg w (col D z) f = avg w univ (fun x => D x z * f x) := by
  unfold col avg
  rw [sum_filter]
  congr 1
  exact sum_congr rfl fun x _ => by rcases hd.bits x z with h|h <;> simp [h]

theorem col_mass (hd : Relation D A) (w : ℝ) (z : α) :
    mass w (col D z) = deg w D z univ := by
  have h := avg_col hd w z (fun _ => 1)
  simp only [avg_const, mul_one] at h
  exact h.trans (avg_congr fun x _ => hd.symm x z)

/-- Mark pairs with common-neighbour mass below the given threshold. -/
def bad (w : ℝ) (D : α → α → ℝ) (v : ℝ) (x y : α) : ℝ :=
  if two w D x y < v then 1 else 0

theorem bad_nn (w : ℝ) (D : α → α → ℝ) (v : ℝ) (x y : α) :
    0 ≤ bad w D v x y := by
  unfold bad; split <;> simp

theorem bad_mass_le (hw : 0 ≤ w) (v : ℝ) {s' t' : Finset α}
    (hs : s ⊆ s') (ht : t ⊆ t') :
    edges w (bad w D v) s t ≤ edges w (bad w D v) s' t' :=
  (avg_le hw (fun x _ => avg_mono hw ht fun y _ => bad_nn w D v x y)).trans
    (avg_mono hw hs fun x _ => avg_nonneg hw fun y _ => bad_nn w D v x y)

theorem col_pairs (hd : Relation D A) (B : α → α → ℝ) (w : ℝ) :
    avg w univ (fun z => edges w B (col D z) (col D z)) =
      avg w univ (fun x => avg w univ (fun y => two w D x y * B x y)) := by
  have h (z : α) : edges w B (col D z) (col D z) =
      avg w univ (fun x => avg w univ (fun y => D x z * D y z * B x y)) := by
    rw [edges, avg_col hd]
    apply avg_congr
    intro x _
    rw [deg, avg_col hd, ← mul_avg]
    exact avg_congr fun _ _ => (mul_assoc _ _ _).symm
  simp_rw [h]
  rw [avg_comm w univ univ (fun z x => avg w univ (fun y => D x z * D y z * B x y))]
  apply avg_congr
  intro x _
  rw [avg_comm w univ univ (fun z y => D x z * D y z * B x y)]
  exact avg_congr fun y _ => avg_mul _ _ _ _

theorem bad_pairs_mean (hd : Relation D A) (hw : 0 ≤ w) {v : ℝ} (hv : 0 ≤ v) :
    avg w univ (fun z => edges w (bad w D v) (col D z) (col D z)) ≤
      mass w (univ : Finset α) * (mass w (univ : Finset α) * v) := by
  rw [col_pairs hd]
  have hf (x y : α) : two w D x y * bad w D v x y ≤ v := by
    unfold bad
    split
    · rename_i hx
      simpa using hx.le
    · simpa using hv
  conv_rhs =>
    rw [← avg_const w (univ : Finset α) v,
        ← avg_const w (univ : Finset α) (avg w univ (fun _ : α => v))]
  exact avg_le hw fun x _ => avg_le hw fun y _ => hf x y

/-- A deterministic averaging version of the random-column choice. -/
theorem choose_col (hd : Relation D A) (hw : 0 ≤ w)
    (hm : mass w (univ : Finset α) ≤ 2)
    {κ σ v : ℝ} (hk : 0 < κ) (hs : 0 < σ) (hv : 0 ≤ v)
    (hvs : 100 * v ≤ κ * σ ^ 2) (hdense : 4 * κ ≤ edges w D univ univ) :
    ∃ U ⊆ A, κ ≤ mass w U ∧ edges w (bad w D v) U U ≤ σ ^ 2 / 2 := by
  by_contra! h
  have hi (z : α) :
      mass w (col D z) * σ ^ 2 ≤ κ * σ ^ 2 +
        4 * edges w (bad w D v) (col D z) (col D z) := by
    by_cases hu : κ ≤ mass w (col D z)
    · have hh := h _ (col_subset hd z) hu
      have h2 := (mass_mono hw (subset_univ (col D z))).trans hm
      linarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg σ), mul_pos hk (sq_pos_of_pos hs)]
    · have hh : 0 ≤ edges w (bad w D v) (col D z) (col D z) :=
        avg_nonneg hw fun x _ => avg_nonneg hw fun y _ => bad_nn w D v x y
      linarith [mul_le_mul_of_nonneg_right (not_le.mp hu).le (sq_nonneg σ)]
  have hi' := avg_le (s := univ) (f := fun z => mass w (col D z) * σ ^ 2)
    (g := fun z => κ * σ ^ 2 + 4 * edges w (bad w D v) (col D z) (col D z))
    hw (fun z _ => hi z)
  simp_rw [col_mass hd, avg_mul, avg_add, avg_const, mul_avg] at hi'
  have hbad := bad_pairs_mean hd hw hv
  have hm0 := mass_nonneg hw (univ : Finset α)
  have hmm : mass w (univ : Finset α) * (mass w (univ : Finset α) * v) ≤ 2 * (2 * v) :=
    mul_le_mul hm (mul_le_mul_of_nonneg_right hm hv) (mul_nonneg hm0 hv) (by norm_num)
  unfold edges at hdense
  linarith [hbad.trans hmm, mul_le_mul_of_nonneg_right hdense (sq_nonneg σ),
    mul_le_mul_of_nonneg_right hm (mul_pos hk (sq_pos_of_pos hs)).le, mul_pos hk (sq_pos_of_pos hs)]

theorem common_mass (hd : Relation D A) (w : ℝ) (s t : Finset α) :
    edges w (two w D) s t =
      avg w univ (fun z => deg w D z s * deg w D z t) := by
  have eq (x : α) : deg w (two w D) x t =
      avg w univ (fun z => D x z * deg w D z t) := by
    unfold deg two
    rw [avg_comm w t univ (fun y z => D x z * D y z)]
    exact avg_congr fun z _ => (avg_congr fun y _ =>
      congrArg (D x z * ·) (hd.symm y z)).trans (mul_avg _ _ _ _)
  unfold edges
  simp_rw [eq]
  rw [avg_comm w s univ (fun x z => D x z * deg w D z t)]
  exact avg_congr fun z _ => (avg_congr fun x _ =>
    congrArg (· * deg w D z t) (hd.symm x z)).trans (avg_mul _ _ _ _)

theorem good_pairs (hd : Relation D A) (hw : 0 ≤ w) (v : ℝ)
    (s t : Finset α) :
    (mass w s * mass w t - edges w (bad w D v) s t) * v ≤ edges w (two w D) s t := by
  have hp (x y : α) : (1 - bad w D v x y) * v ≤ two w D x y := by
    unfold bad
    split
    · have h : 0 ≤ two w D x y :=
        avg_nonneg hw fun z _ => mul_nonneg (hd.nonneg x z) (hd.nonneg y z)
      simpa using h
    · rename_i h
      simpa using le_of_not_gt h
  have h := avg_le (s := s)
    (f := fun x => avg w t (fun y => (1 - bad w D v x y) * v))
    (g := fun x => deg w (two w D) x t) hw fun x _ => avg_le hw (fun y _ => hp x y)
  simp only [avg_mul, avg_sub, avg_const, mul_one] at h
  exact h

end Chowla.Paths
end
end

-- Chowla.Paths.Reach
/-! # From a dense relation to four-step paths

A rectangular lower bound for the two-step kernel suffices.
All losses and the dependence on the size of the two test subsets are explicit.
-/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} [Fintype α] {w : ℝ} {T D : α → α → ℝ}
  {A U S R : Finset α} {κ σ v h η β : ℝ}

/-- The lower bound holding simultaneously for all large subsets of U. -/
def PathBound (w : ℝ) (T : α → α → ℝ) (U : Finset α) (σ β : ℝ) : Prop :=
  ∀ S ⊆ U, ∀ R ⊆ U, σ ≤ mass w S → σ ≤ mass w R → β ≤ quad w T S R

/-- Atomwise lower bounds on T² are unnecessary. This uniform family of
cut inequalities is the only comparison used to choose the good set. -/
def Detects (w : ℝ) (T D : α → α → ℝ) (h η : ℝ) : Prop :=
  ∀ s t, h * edges w D s t ≤ edges w (two w T) s t + η

theorem common_cut (hd : Relation D A) (hw : 0 ≤ w)
    (hm : mass w (univ : Finset α) ≤ 2) (S R Z : Finset α) [DecidableEq α] :
    edges w (two w D) S R ≤ 2 * (edges w D Z S + edges w D (univ \ Z) R) := by
  rw [common_mass hd]
  let p := fun z => deg w D z S * deg w D z R
  rw [← avg_sdiff (subset_univ Z) w p, add_comm, mul_add]
  apply add_le_add
  · unfold edges
    rw [← mul_avg]
    apply avg_le hw
    intro z _
    exact (mul_le_mul_of_nonneg_left
      ((hd.deg_mass hw z R).trans ((mass_mono hw (subset_univ R)).trans hm))
      (hd.deg_nn hw z S)).trans_eq (mul_comm _ _)
  · unfold edges
    rw [← mul_avg]
    apply avg_le hw
    intro z _
    exact mul_le_mul_of_nonneg_right
      ((hd.deg_mass hw z S).trans ((mass_mono hw (subset_univ S)).trans hm))
      (hd.deg_nn hw z R)

theorem small_bad_common (hd : Relation D A) (hw : 0 ≤ w) (hs : 0 < σ) (hv : 0 ≤ v)
    (hb : edges w (bad w D v) U U ≤ σ ^ 2 / 2) (hSU : S ⊆ U) (hRU : R ⊆ U)
    (hS : σ ≤ mass w S) (hR : σ ≤ mass w R) :
    v * σ ^ 2 / 2 ≤ edges w (two w D) S R := by
  have hst := mul_le_mul hS hR hs.le (mass_nonneg hw S)
  have hbad := (bad_mass_le (D := D) hw v hSU hRU).trans hb
  refine le_trans ?_ (good_pairs hd hw v S R)
  have h0 : σ ^ 2 / 2 ≤ mass w S * mass w R - edges w (bad w D v) S R := by
    linarith
  linarith [mul_le_mul_of_nonneg_right h0 hv]

theorem lower_min (hd : Relation D A) (hw : 0 ≤ w)
    (hm : mass w (univ : Finset α) ≤ 2) (ht : Detects w T D h η)
    (hh : 0 ≤ h) (he : 16 * η ≤ h * v * σ ^ 2)
    (hc : v * σ ^ 2 / 2 ≤ edges w (two w D) S R) :
    h * v * σ ^ 2 / 8 ≤ avg w univ (fun z =>
      min (deg w (two w T) z S) (deg w (two w T) z R)) := by
  classical
  let f := fun z => deg w (two w T) z S
  let g := fun z => deg w (two w T) z R
  let Z := univ.filter fun z => f z ≤ g z
  have hZ : avg w Z (fun z => min (f z) (g z)) = edges w (two w T) Z S :=
    avg_congr fun z hz => min_eq_left (mem_filter.mp hz).2
  have hY : avg w (univ \ Z) (fun z => min (f z) (g z)) =
      edges w (two w T) (univ \ Z) R := by
    apply avg_congr
    intro z hz
    have hn : ¬ f z ≤ g z := fun hle =>
      (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨mem_univ _, hle⟩)
    exact min_eq_right (le_of_not_ge hn)
  have hp := hc.trans (common_cut hd hw hm S R Z)
  change _ ≤ avg w univ (fun z => min (f z) (g z))
  rw [← avg_sdiff (subset_univ Z), hZ, hY]
  linarith [mul_le_mul_of_nonneg_left hp hh, ht Z S, ht (univ \ Z) R]

theorem quad_of_min (hw : Bounds w T) (hm : mass w (univ : Finset α) ≤ 2)
    {b : ℝ} (hb : 0 ≤ b) (hmin : b ≤ avg w univ (fun z =>
      min (deg w (two w T) z S) (deg w (two w T) z R))) :
    b ^ 2 / 2 ≤ quad w T S R := by
  let f := fun z => deg w (two w T) z S
  let g := fun z => deg w (two w T) z R
  have hle : avg w univ (fun z => min (f z) (g z) ^ 2) ≤ quad w T S R := by
    apply avg_le hw.hw
    intro z _
    have hnn : 0 ≤ min (f z) (g z) :=
      le_min (hw.two.deg_nn z S) (hw.two.deg_nn z R)
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) hnn (hw.two.deg_nn z S)
  have h1 := pow_le_pow_left₀ hb hmin 2
  have h2 := h1.trans (avg_sq_le w univ (fun z => min (f z) (g z)))
  have h3 := mul_le_mul hm hle (avg_nonneg hw.hw fun _ _ => sq_nonneg _) (by norm_num)
  linarith [h2.trans h3]

/-- Dense bounded relation implies a uniform four-step lower bound on a large set.
The vertex subset can be chosen inside a prescribed set of high-degree vertices. -/
theorem four_step_of_detects (hw : Bounds w T)
    (hm : mass w (univ : Finset α) ≤ 2) (hd : Relation D A)
    (ht : Detects w T D h η) (hdense : 4 * κ ≤ edges w D univ univ)
    (hk : 0 < κ) (hs : 0 < σ) (hv : 0 ≤ v) (hh : 0 ≤ h)
    (hvs : 100 * v ≤ κ * σ ^ 2) (he : 16 * η ≤ h * v * σ ^ 2) :
    ∃ U ⊆ A, κ ≤ mass w U ∧ PathBound w T U σ ((h * v * σ ^ 2 / 8) ^ 2 / 2) := by
  obtain ⟨U, hU, hu, hb⟩ := choose_col hd hw.hw hm hk hs hv hvs hdense
  refine ⟨U, hU, hu, ?_⟩
  intro S hS R hR hsm hrm
  have hc := small_bad_common hd hw.hw hs hv hb hS hR hsm hrm
  exact quad_of_min hw hm (by positivity) (lower_min hd hw.hw hm ht hh he hc)

/-- The four-step property survives a further thinning of the edge kernel. -/
theorem PathBound.thin (hp : PathBound w T U σ β) {T' : α → α → ℝ}
    (hT : Bounds w T) (hT' : Bounds w T') (hle : ∀ x y, T' x y ≤ T x y)
    {U' : Finset α} (hu : U' ⊆ U)
    {β' : ℝ} (hb : β' + 4 * (edges w T univ univ - edges w T' univ univ) ≤ β) :
    PathBound w T' U' σ β' := by
  intro s hs t ht hs' ht'
  linarith [hp s (hs.trans hu) t (ht.trans hu) hs' ht', quad_loss hT hT' hle s t]

end Chowla.Paths
end
end

-- Chowla.Paths.Comparison
/-! # From entrywise spectral domination to the trace bound

Only the error kernel in the majorant is tested on signed functions.
The subgraph kernel is compared entrywise on nonnegative integrands.
-/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} [Fintype α] {w C ε : ℝ} {T E : α → α → ℝ}

/-- A finite quadratic form estimate for the error kernel. -/
def SmallForm (w ε : ℝ) (E : α → α → ℝ) : Prop :=
  ∀ f, |form w E univ univ f f| ≤ ε * dot w univ f f

/-- The input from the comparison of the prime multiplier with a bounded kernel.
The constant kernel C can replace any entrywise bounded main part. -/
structure Majorant (w C ε : ℝ) (T : α → α → ℝ) : Prop where
  Cpos : 1 ≤ C
  eps : 0 ≤ ε
  error : ∃ E, (∀ x y, T x y ≤ C + E x y) ∧ SmallForm w ε E

theorem Majorant.mono {T' : α → α → ℝ} (h : Majorant w C ε T)
    (hle : ∀ x y, T' x y ≤ T x y) : Majorant w C ε T' := by
  obtain ⟨E, he, hs⟩ := h.error
  exact ⟨h.Cpos, h.eps, E, fun x y => (hle x y).trans (he x y), hs⟩

theorem Majorant.nonneg (h : Majorant w C ε T) : 0 ≤ C :=
  zero_le_one.trans h.Cpos

theorem Majorant.weighted (h : Majorant w C ε T) (hw : 0 ≤ w)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    form w T univ univ f f ≤ C * avg w univ f ^ 2 + ε * dot w univ f f := by
  obtain ⟨E, he, hs⟩ := h.error
  calc
    _ ≤ total w (fun x y => C * (f x * f y) + E x y * (f x * f y)) univ univ := by
      apply edges_le hw
      intro x _ y _
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (he x y) (mul_nonneg (hf _) (hf _))
    _ = C * avg w univ f ^ 2 + form w E univ univ f f := by
      rw [total_add, mul_total, total_prod, sq]; rfl
    _ ≤ _ := add_le_add le_rfl ((le_abs_self _).trans (hs f))

section Indicator
variable [DecidableEq α]

def ind (s : Finset α) (x : α) : ℝ := if x ∈ s then 1 else 0

theorem avg_ind (w : ℝ) (s : Finset α) : avg w univ (ind s) = mass w s := by
  simp [ind, avg, mass]

theorem avg_ind_mul (w : ℝ) (s : Finset α) (f : α → ℝ) :
    avg w univ (fun x => ind s x * f x) = avg w s f := by
  simp [ind, avg]

theorem dot_ind (w : ℝ) (s : Finset α) : dot w univ (ind s) (ind s) = mass w s := by
  rw [dot, avg_ind_mul]
  have h : avg w s (ind s) = avg w s (fun _ => 1) :=
    avg_congr fun x hx => by simp [ind, hx]
  rw [h, avg_const, mul_one]

theorem form_ind (w : ℝ) (T : α → α → ℝ) (s t : Finset α) :
    form w T univ univ (ind s) (ind t) = edges w T s t := by
  rw [form_step, dot, avg_ind_mul]
  apply avg_congr
  intro x _
  unfold step
  simp_rw [mul_comm (T x _), avg_ind_mul]; rfl

theorem dot_ind_mul (w : ℝ) (s : Finset α) (e f : α → ℝ) :
    dot w univ e (fun x => ind s x * f x) = dot w s e f := by
  unfold dot
  simp_rw [mul_left_comm (e _) (ind s _), avg_ind_mul]

theorem dot_ind_self (w : ℝ) (s : Finset α) (f : α → ℝ) :
    dot w univ (fun x => ind s x * f x) (fun x => ind s x * f x) = dot w s f f := by
  rw [dot_ind_mul]
  exact avg_congr fun x hx => by simp [ind, hx]

end Indicator

theorem Majorant.square (h : Majorant w C ε T) (hw : 0 ≤ w) (s : Finset α) :
    edges w T s s ≤ C * mass w s ^ 2 + ε * mass w s := by
  classical
  have hn : ∀ x, 0 ≤ ind s x := fun x => by unfold ind; split <;> simp
  simpa only [form_ind, avg_ind, dot_ind] using h.weighted hw (ind s) hn

/-- The absolute spectral weights on the diagonal. -/
def diagonalMass (e : α → α → ℝ) (c : α → ℝ) (x : α) : ℝ :=
  ∑ i, |c i| * e i x ^ 2

theorem diagonalMass_nonneg (e : α → α → ℝ) (c : α → ℝ) (x : α) :
    0 ≤ diagonalMass e c x := sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)

theorem diagonalMass_sq (w : ℝ) (e : α → α → ℝ) (c : α → ℝ) :
    dot w univ (diagonalMass e c) (diagonalMass e c) =
      ∑ i, ∑ j, |c i * c j| * dot w univ (fun x => e i x * e j x)
        (fun x => e i x * e j x) := by
  unfold dot diagonalMass
  simp only [sum_mul, mul_sum, avg_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← mul_avg]
  apply avg_congr
  intro x _
  rw [abs_mul]
  ring

theorem total_diag_sq (w : ℝ) (E e : α → α → ℝ) (c : α → ℝ) :
    total w (fun x y => E x y * diag e c x y ^ 2) univ univ =
      ∑ i, ∑ j, (c i * c j) * form w E univ univ (fun x => e i x * e j x)
        (fun x => e i x * e j x) := by
  simp only [diag, sq, sum_mul, mul_sum, total_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold form
  rw [← mul_avg]
  apply avg_congr
  intro x _
  rw [← mul_avg]
  exact avg_congr fun _ _ => by ring

theorem SmallForm.diag_sq (h : SmallForm w ε E) (e : α → α → ℝ) (c : α → ℝ) :
    total w (fun x y => E x y * diag e c x y ^ 2) univ univ ≤
      ε * dot w univ (diagonalMass e c) (diagonalMass e c) := by
  rw [total_diag_sq, diagonalMass_sq, mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  refine (le_abs_self _).trans ?_
  rw [abs_mul, mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

theorem Majorant.diag_sq (h : Majorant w C ε T) (hw : 0 ≤ w)
    (e : α → α → ℝ) (c : α → ℝ) :
    total w (fun x y => T x y * diag e c x y ^ 2) univ univ ≤
      C * total w (fun x y => diag e c x y ^ 2) univ univ +
      ε * dot w univ (diagonalMass e c) (diagonalMass e c) := by
  obtain ⟨E, he, hs⟩ := h.error
  refine le_trans (b := total w (fun x y =>
    C * diag e c x y ^ 2 + E x y * diag e c x y ^ 2) univ univ) ?_ ?_
  · apply edges_le hw
    intro x _ y _
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (he x y) (sq_nonneg _)
  · rw [total_add, mul_total]
    exact add_le_add le_rfl (hs.diag_sq _ _)

end Chowla.Paths
end
end

-- Chowla.Paths.Prune
/-! # Pruning by maximizing retained mass minus a vertex penalty -/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} {w d : ℝ} {T : α → α → ℝ} {A B : Finset α}

section Erase
variable [DecidableEq α] {x : α}

theorem edges_erase (hx : x ∈ A) (w : ℝ) (T : α → α → ℝ) (B : Finset α) :
    edges w T A B = w * deg w T x B + edges w T (A.erase x) B := by
  have h := avg_insert (notMem_erase x A) w (fun y => deg w T y B)
  rw [insert_erase hx] at h
  exact h

theorem mass_erase (hx : x ∈ A) (w : ℝ) : mass w A = w + mass w (A.erase x) := by
  have h := mass_insert (notMem_erase x A) w
  rw [insert_erase hx] at h
  exact h

theorem score_degree (hw : 0 < w) (hx : x ∈ A)
    (h : edges w T (A.erase x) B - d * mass w (A.erase x) ≤
      edges w T A B - d * mass w A) : d ≤ deg w T x B := by
  rw [edges_erase hx, mass_erase hx] at h
  exact le_of_mul_le_mul_left (by linarith) hw

end Erase

variable [Fintype α]

/-- Removing vertices of too small degree costs at most twice the
threshold times the ambient mass, counting both directions. -/
theorem prune (ht : Bounds w T) (hw : 0 < w) (hd : 0 ≤ d) (A : Finset α) :
    ∃ B ⊆ A, edges w T A A - 2 * d * mass w A ≤ edges w T B B ∧
      ∀ x ∈ B, d ≤ deg w T x B := by
  classical
  obtain ⟨B, hB, hmax⟩ := A.powerset.exists_max_image
    (fun B => edges w T B B - 2 * d * mass w B) ⟨A, mem_powerset.mpr (Subset.refl _)⟩
  have hBA := mem_powerset.mp hB
  refine ⟨B, hBA, ?_, ?_⟩
  · refine (hmax A (mem_powerset.mpr (Subset.refl _))).trans ?_
    exact sub_le_self _ (mul_nonneg (by positivity) (mass_nonneg ht.hw _))
  intro x hx
  have hmax' := hmax (B.erase x) (mem_powerset.mpr ((erase_subset x B).trans hBA))
  change edges w T (B.erase x) (B.erase x) - 2 * d * mass w (B.erase x) ≤
    edges w T B B - 2 * d * mass w B at hmax'
  have h1 := edges_erase hx w T B
  have h2 := edges_erase hx w T (B.erase x)
  have h3 := edges_swap ht.symm w (B.erase x) B
  have h4 := mul_le_mul_of_nonneg_left (ht.deg_mono x (erase_subset x B)) ht.hw
  have h5 := mass_erase hx w
  rw [h5] at hmax'
  exact le_of_mul_le_mul_left (by linarith) hw

/-- Minimum degree on two possibly overlapping sides. The chosen copies are
independent, so a vertex in both sides has both degree guarantees. -/
theorem prune_pair (ht : Bounds w T) (hw : 0 < w) (hd : 0 ≤ d) (A B : Finset α) :
    ∃ U ⊆ A, ∃ W ⊆ B, edges w T A B - d * (mass w A + mass w B) ≤ edges w T U W ∧
      (∀ x ∈ U, d ≤ deg w T x W) ∧ (∀ x ∈ W, d ≤ deg w T x U) := by
  classical
  let score (P : Finset α × Finset α) :=
    edges w T P.1 P.2 - d * (mass w P.1 + mass w P.2)
  have hAB : (A,B) ∈ A.powerset ×ˢ B.powerset := by simp
  obtain ⟨⟨U,W⟩, h, hmax⟩ := (A.powerset ×ˢ B.powerset).exists_max_image score ⟨_, hAB⟩
  have hU := mem_powerset.mp (mem_product.mp h).1
  have hW := mem_powerset.mp (mem_product.mp h).2
  refine ⟨U,hU,W,hW,?_,?_,?_⟩
  · refine (hmax (A,B) hAB).trans ?_
    exact sub_le_self _ (mul_nonneg hd (add_nonneg (mass_nonneg ht.hw _) (mass_nonneg ht.hw _)))
  · intro x hx
    have hh := hmax (U.erase x,W)
      (mem_product.mpr ⟨mem_powerset.mpr ((erase_subset x U).trans hU), (mem_product.mp h).2⟩)
    dsimp [score] at hh
    exact score_degree hw hx (by linarith)
  · intro x hx
    have hh := hmax (U,W.erase x)
      (mem_product.mpr ⟨(mem_product.mp h).1, mem_powerset.mpr ((erase_subset x W).trans hW)⟩)
    dsimp [score] at hh
    rw [edges_swap ht.symm w U (W.erase x), edges_swap ht.symm w U W] at hh
    exact score_degree hw hx (by linarith)

theorem min_degree_mass (ht : Bounds w T) (h : ∀ x ∈ A, d ≤ deg w T x B) :
    d * mass w A ≤ edges w T A B := by
  rw [mul_comm, ← avg_const]
  exact avg_le ht.hw h

theorem bipartite (ht : Bounds w T) (hw : 0 < w) (hm : mass w (univ : Finset α) ≤ 2)
    {d₀ κ : ℝ} (hd₀ : 0 ≤ d₀) (hd : 0 ≤ d) (hk : κ ≤ mass w A)
    (hdeg : ∀ x ∈ A, d₀ ≤ deg w T x B) (hsmall : 5 * d ≤ d₀ * κ) :
    ∃ U ⊆ A, ∃ W ⊆ B, d ≤ mass w U ∧ d ≤ mass w W ∧
      (∀ x ∈ U, d ≤ deg w T x W) ∧ (∀ x ∈ W, d ≤ deg w T x U) := by
  obtain ⟨U,hU,W,hW,he,h₁,h₂⟩ := prune_pair ht hw hd A B
  have h1 := (mul_le_mul_of_nonneg_left hk hd₀).trans (min_degree_mass ht hdeg)
  have h2 : mass w A + mass w B ≤ 4 := by
    linarith [(mass_mono ht.hw (subset_univ A)).trans hm, (mass_mono ht.hw (subset_univ B)).trans hm]
  have h3 : d ≤ edges w T U W := by
    linarith [mul_le_mul_of_nonneg_left h2 hd]
  exact ⟨U, hU, W, hW, h3.trans (ht.edges_mass U W),
    (h3.trans_eq (edges_swap ht.symm w U W)).trans (ht.edges_mass W U), h₁, h₂⟩

end Chowla.Paths
end
end

-- Chowla.Paths.Layers
/-! # Growing four layers and controlling the paths that leave them

A four-step walk has two legs of length two, one from each endpoint.
Discarded mass is estimated separately for the two legs.
-/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} [Fintype α] {w d β σ : ℝ} {T T' : α → α → ℝ}
  {s t V W U : Finset α}

theorem leg_mass (h : Bounds w T) (s : Finset α) :
    edges w (two w T) univ s =
      avg w univ (fun z => deg w T z univ * deg w T z s) := by
  unfold edges
  simp_rw [deg_two h]
  exact step_sum h (fun z => deg w T z s)

theorem quad_loss_legs (h : Bounds w T) (h' : Bounds w T') (hle : ∀ x y, T' x y ≤ T x y)
    (s t : Finset α) :
    quad w T s t - quad w T' s t ≤
      (edges w (two w T) univ s - edges w (two w T') univ s) +
      (edges w (two w T) univ t - edges w (two w T') univ t) := by
  unfold quad edges
  rw [← avg_sub, ← avg_sub, ← avg_sub, ← avg_add]
  apply avg_le h.hw
  intro x _
  have hd (u : Finset α) : deg w (two w T') x u ≤ deg w (two w T) x u :=
    avg_le h.hw fun y _ => two_le h h' hle x y
  linarith [mul_nonneg (sub_nonneg.mpr (hd s)) (sub_nonneg.mpr (h.two.deg_le x t)),
    mul_nonneg (sub_nonneg.mpr (hd t)) (sub_nonneg.mpr (h'.two.deg_le x s))]

variable [DecidableEq α]

/-- Induced subgraph, viewed as a kernel on the fixed ambient space. -/
def cut (T : α → α → ℝ) (V : Finset α) (x y : α) : ℝ :=
  if x ∈ V ∧ y ∈ V then T x y else 0

theorem cut_le (h : Bounds w T) (V : Finset α) (x y : α) : cut T V x y ≤ T x y := by
  unfold cut
  split
  · exact le_rfl
  · exact h.nonneg _ _

theorem cut_mono (h : Bounds w T) (hle : ∀ x y, T x y ≤ T' x y)
    (hV : V ⊆ W) (x y : α) : cut T V x y ≤ cut T' W x y := by
  unfold cut
  split
  · rename_i hxy
    rw [ite_eq_left ⟨hV hxy.1, hV hxy.2⟩]
    exact hle _ _
  · split
    · exact (h.nonneg _ _).trans (hle _ _)
    · exact le_rfl

theorem Bounds.cut (h : Bounds w T) (V : Finset α) : Bounds w (cut T V) where
  hw := h.hw
  nonneg x y := by unfold Chowla.Paths.cut; split; exact h.nonneg _ _; exact le_rfl
  symm x y := by simp only [Chowla.Paths.cut, h.symm x y, and_comm]
  row x := (avg_le h.hw fun y _ => cut_le h V x y).trans (h.row x)

omit [Fintype α] in
theorem deg_cut {x : α} (hx : x ∈ V) (hs : s ⊆ V) :
    deg w (cut T V) x s = deg w T x s :=
  avg_congr fun _ hy => ite_eq_left ⟨hx,hs hy⟩

theorem deg_cut_univ {x : α} (hx : x ∈ V) :
    deg w (cut T V) x univ = deg w T x V := by
  unfold deg cut
  simp [hx, avg]

theorem edges_cut_univ (w : ℝ) (T : α → α → ℝ) (V : Finset α) :
    edges w (cut T V) univ univ = edges w T V V := by
  unfold edges
  rw [← avg_ind_mul w V]
  apply avg_congr
  intro x _
  by_cases hx : x ∈ V
  · simp [deg_cut_univ hx, ind, hx]
  · simp [deg, cut, avg, ind, hx]

/-- One layer of vertices with substantial weighted degree into its predecessor. -/
def grow (w : ℝ) (T : α → α → ℝ) (d : ℝ) (V : Finset α) : Finset α :=
  V ∪ univ.filter fun x => d ≤ deg w T x V

theorem subset_grow (w : ℝ) (T : α → α → ℝ) (d : ℝ) (V : Finset α) :
    V ⊆ grow w T d V := subset_union_left

theorem outside_grow {x : α} (hx : x ∉ grow w T d V) : deg w T x V < d :=
  lt_of_not_ge fun hn => hx (mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,hn⟩)))

theorem new_grow {x : α} (hx : x ∈ grow w T d V \ V) : d ≤ deg w T x V := by
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
  exact (mem_filter.mp ((mem_union.mp h₁).resolve_left h₂)).2

def layer (w : ℝ) (T : α → α → ℝ) (d : ℝ) (V : Finset α) : ℕ → Finset α
  | 0 => V
  | n + 1 => grow w T d (layer w T d V n)

theorem layer_mono (w : ℝ) (T : α → α → ℝ) (d : ℝ) (V : Finset α) :
    Monotone (layer w T d V) :=
  monotone_nat_of_le_succ fun _ => subset_grow _ _ _ _

theorem layer_init (w : ℝ) (T : α → α → ℝ) (d : ℝ) (V : Finset α) (i : ℕ) :
    V ⊆ layer w T d V i :=
  layer_mono w T d V (Nat.zero_le i)

theorem layer_new {x : α} {i : ℕ}
    (hx : x ∈ layer w T d V (i+1) \ layer w T d V i) :
    d ≤ deg w T x (layer w T d V i) := new_grow hx

/-- With two retained layers, the whole loss for one leg is at most 4d. -/
theorem layer_leg_loss (h : Bounds w T) (hm : mass w (univ : Finset α) ≤ 2)
    (hd : 0 ≤ d) (hs : s ⊆ V) (hW : grow w T d (grow w T d V) ⊆ W) :
    edges w (two w T) univ s - edges w (two w (cut T W)) univ s ≤ 4 * d := by
  let A := grow w T d V
  have hA : A ⊆ W := (subset_grow _ _ _ A).trans hW
  have hs' : s ⊆ W := (hs.trans (subset_grow w T d V)).trans hA
  have hf (x : α) :
      deg w T x univ * deg w T x s - deg w (cut T W) x univ * deg w (cut T W) x s ≤
        d + ind A x * deg w T x (univ \ W) := by
    by_cases hx : x ∈ A
    · rw [deg_cut_univ (hA hx), deg_cut (hA hx) hs', ← sub_mul]
      have hh : deg w T x univ - deg w T x W = deg w T x (univ \ W) :=
        sub_eq_of_eq_add (avg_sdiff (subset_univ W) w (T x)).symm
      rw [hh, ind, ite_eq_left hx, one_mul]
      exact (mul_le_of_le_one_right (h.deg_nn _ _) (h.deg_le _ _)).trans
        (le_add_of_nonneg_left hd)
    · rw [ind, ite_eq_right hx, zero_mul, add_zero]
      refine (sub_le_self _ (mul_nonneg ((h.cut W).deg_nn _ _) ((h.cut W).deg_nn _ _))).trans ?_
      exact (mul_le_of_le_one_left (h.deg_nn _ _) (h.row x)).trans
        ((h.deg_mono x hs).trans (outside_grow hx).le)
  rw [leg_mass h, leg_mass (h.cut W), ← avg_sub]
  refine le_trans (avg_le h.hw (g := fun x => d + ind A x * deg w T x (univ \ W))
    (fun x _ => hf x)) ?_
  rw [avg_add, avg_const, avg_ind_mul]
  change _ + edges w T A (univ \ W) ≤ _
  rw [edges_swap h.symm]
  have hb : edges w T (univ \ W) A ≤ mass w (univ \ W) * d := by
    rw [← avg_const]
    exact avg_le h.hw fun x hx => (outside_grow
      (fun hg => (mem_sdiff.mp hx).2 (hW hg) : x ∉ grow w T d A)).le
  have hm' := (mass_mono h.hw (subset_univ (univ \ W))).trans hm
  linarith [mul_le_mul_of_nonneg_right hm hd, mul_le_mul_of_nonneg_right hm' hd]

theorem PathBound.layers (hp : PathBound w T U σ β) (h : Bounds w T)
    (hm : mass w (univ : Finset α) ≤ 2) (hd : 0 ≤ d) (hsmall : 32 * d ≤ β)
    (hu : U ⊆ V) :
    PathBound w (cut T (layer w T d V 4)) U σ (3 * β / 4) := by
  let L := layer w T d V 4
  have hL : grow w T d (grow w T d V) ⊆ L :=
    layer_mono w T d V (show 2 ≤ 4 by decide)
  intro s hs t ht hs' ht'
  have hq := quad_loss_legs h (h.cut L) (cut_le h L) s t
  change 3 * β / 4 ≤ quad w (cut T L) s t
  linarith [layer_leg_loss h hm hd (hs.trans hu) hL,
    layer_leg_loss h hm hd (ht.trans hu) hL, hp s hs t ht hs' ht']

end Chowla.Paths
end
end

-- Chowla.Paths.Charge
/-! # Cumulative pruning without loss at each stage

Keep two kernels. T is the fixed original kernel and G has undergone only
outer deletions. The vertices in R were removed by pruning. A deleted
vertex is charged against a loss in its row or against its neighbours in R.
-/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} [Fintype α] {w C ε d b E : ℝ} {T G G' : α → α → ℝ}
  {R R' : Finset α}

/-- Every removed vertex had a sufficient deficit when it was removed.
This invariant is monotone as further edges and vertices are removed. -/
def Charged (w d : ℝ) (T G : α → α → ℝ) (R : Finset α) : Prop :=
  ∀ x ∈ R, d / 2 ≤ deg w T x R + (deg w T x univ - deg w G x univ)

theorem Charged.mono (hc : Charged w d T G R) (hw : 0 ≤ w)
    (hgg : ∀ x y, G' x y ≤ G x y) : Charged w d T G' R := by
  intro x hx
  have hh : deg w G' x univ ≤ deg w G x univ := avg_le hw fun y _ => hgg x y
  linarith [hc x hx]

theorem Charged.initialSegment (hc : Charged w d T G R) (ht : Bounds w T)
    (hcomp : Majorant w C ε T) (hle : ∀ x y, G x y ≤ T x y)
    (he : edges w T univ univ - edges w G univ univ ≤ E) :
    d / 2 * mass w R ≤ E + C * mass w R ^ 2 + ε * mass w R := by
  have h₁ := avg_le ht.hw (s := R) (f := fun _ => d / 2)
    (g := fun x => deg w T x R + (deg w T x univ - deg w G x univ)) hc
  rw [avg_const, avg_add, avg_sub] at h₁
  have h₂ : edges w T R univ - edges w G R univ ≤ E := by
    refine le_trans ?_ he
    unfold edges
    rw [← avg_sub, ← avg_sub]
    exact avg_mono ht.hw (subset_univ R) fun x _ =>
      sub_nonneg.mpr (show deg w G x univ ≤ deg w T x univ from avg_le ht.hw fun y _ => hle x y)
  have h₃ := hcomp.square ht.hw R
  unfold edges at h₂ h₃
  linarith

/-- Inequalities guaranteeing that a single vertex cannot cross the
excluded interval of the pruning estimate. E is a cumulative budget. -/
structure Budget (w C ε d b E : ℝ) : Prop where
  dpos : 0 < d
  bpos : 0 ≤ b
  atom : w ≤ b
  width : 8 * C * b ≤ d
  noise : 8 * ε ≤ d
  cap : 8 * E ≤ d * b

theorem Budget.tight {E' : ℝ} (h : Budget w C ε d b E) (he : E' ≤ E) :
    Budget w C ε d b E' := { h with cap := by linarith [h.cap] }

theorem Budget.small (h : Budget w C ε d b E) (hC : 1 ≤ C) : 8 * b ≤ d := by
  linarith [h.width, mul_le_mul_of_nonneg_right hC h.bpos]

theorem Charged.small (hc : Charged w d T G R) (ht : Bounds w T)
    (hcomp : Majorant w C ε T) (hle : ∀ x y, G x y ≤ T x y)
    (he : edges w T univ univ - edges w G univ univ ≤ E)
    (hb : Budget w C ε d b E) (hR : mass w R ≤ 2 * b) :
    d * mass w R ≤ 8 * E ∧ mass w R ≤ b := by
  have h₁ := hc.initialSegment ht hcomp hle he
  have h₂ : 4 * C * mass w R ≤ d := by
    linarith [mul_le_mul_of_nonneg_left hR hcomp.nonneg, hb.width]
  have hm := mass_nonneg ht.hw R
  have h₃ : d * mass w R ≤ 8 * E := by
    linarith [mul_le_mul_of_nonneg_right h₂ hm, mul_le_mul_of_nonneg_right hb.noise hm]
  exact ⟨h₃, le_of_mul_le_mul_left (h₃.trans hb.cap) hb.dpos⟩

/-- Grow the charged set as far as possible within budget. At the remaining
vertices the loss in the entire row, including pruning, is at most d/2. -/
theorem Charged.close (hc : Charged w d T G R) (ht : Bounds w T)
    (hcomp : Majorant w C ε T) (hle : ∀ x y, G x y ≤ T x y)
    (he : edges w T univ univ - edges w G univ univ ≤ E)
    (hb : Budget w C ε d b E) (hR : mass w R ≤ b) :
    ∃ S : Finset α, R ⊆ S ∧ Charged w d T G S ∧ mass w S ≤ b ∧ d * mass w S ≤ 8 * E ∧
      ∀ x ∉ S, deg w T x S + (deg w T x univ - deg w G x univ) ≤ d / 2 := by
  classical
  let candidates := (univ : Finset α).powerset.filter
    fun S => R ⊆ S ∧ Charged w d T G S ∧ mass w S ≤ b
  have hr : R ∈ candidates :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ R), Subset.refl _, hc, hR⟩
  obtain ⟨S,hS,hmax⟩ := candidates.exists_max_image card ⟨R,hr⟩
  obtain ⟨hrs,hcs,hs⟩ := (mem_filter.mp hS).2
  have hsmall := (hcs.small ht hcomp hle he hb (by linarith [hb.bpos])).1
  refine ⟨S,hrs,hcs,hs,hsmall,?_⟩
  intro x hx
  by_contra! hf
  have hnew : Charged w d T G (insert x S) := by
    intro y hy
    have hy' : d / 2 ≤ deg w T y S + (deg w T y univ - deg w G y univ) := by
      rcases mem_insert.mp hy with hxy | hy'
      · exact hxy.symm ▸ hf.le
      · exact hcs y hy'
    exact hy'.trans (add_le_add (ht.deg_mono y (subset_insert _ _)) le_rfl)
  have hnext : mass w (insert x S) ≤ 2 * b := by
    rw [mass_insert hx]; linarith [hb.atom]
  have hcap := (hnew.small ht hcomp hle he hb hnext).2
  have hyes : insert x S ∈ candidates :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hrs.trans (subset_insert _ _), hnew, hcap⟩
  have hbad := hmax _ hyes
  rw [card_insert_of_notMem hx] at hbad
  exact (Nat.not_succ_le_self _) hbad

variable [DecidableEq α]

def survivors (G : α → α → ℝ) (R : Finset α) := cut G (univ \ R)

theorem Bounds.survivors (h : Bounds w G) (R : Finset α) :
    Bounds w (survivors G R) := h.cut _

theorem survivor_edges_loss (hg : Bounds w G) (R : Finset α) :
    edges w G univ univ - edges w (survivors G R) univ univ ≤ 2 * mass w R := by
  unfold survivors
  rw [edges_cut_univ]
  have he (s : Finset α) :
      edges w G (univ \ R) s + edges w G R s = edges w G univ s :=
    avg_sdiff (subset_univ R) w (fun x => deg w G x s)
  linarith [he univ, he (univ \ R), edges_swap hg.symm w (univ \ R) univ,
    hg.edges_mass R univ, hg.edges_mass R (univ \ R)]

theorem survivor_degree (ht : Bounds w T) (hg : Bounds w G)
    (hle : ∀ x y, G x y ≤ T x y) {x : α} (hx : x ∉ R)
    (hc : deg w T x R + (deg w T x univ - deg w G x univ) ≤ d / 2)
    (s : Finset α) : deg w T x s - deg w (survivors G R) x s ≤ d / 2 := by
  have hle' : ∀ x y, survivors G R x y ≤ T x y :=
    fun a b => (cut_le hg _ a b).trans (hle _ _)
  refine (deg_loss ht.hw hle' x s).trans ?_
  rw [survivors, deg_cut_univ (mem_sdiff.mpr ⟨mem_univ x,hx⟩)]
  have hh : deg w G x (univ \ R) + deg w G x R = deg w G x univ :=
    avg_sdiff (subset_univ R) w (G x)
  have hR : deg w G x R ≤ deg w T x R := avg_le ht.hw fun y _ => hle x y
  linarith

theorem deg_survivors_sdiff {x : α} (G : α → α → ℝ) (R s : Finset α) :
    deg w (survivors G R) x (s \ R) = deg w (survivors G R) x s := by
  unfold deg avg
  congr 1
  apply sum_subset sdiff_subset
  intro y hy hy'
  have hR : y ∈ R := Classical.byContradiction fun hn => hy' (mem_sdiff.mpr ⟨hy,hn⟩)
  simp [survivors, cut, hR]

end Chowla.Paths
end
end

-- Chowla.Paths.History
/-! # Adaptive deletions with a cumulative budget

A state exposes the current surviving kernel G. The auxiliary kernel H
records only deletions made from outside. It is a witness to the invariant,
so a new deletion may be chosen using only the actual remaining graph.
-/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} [Fintype α] [DecidableEq α]
  {w C ε d b E e : ℝ} {T G H U : α → α → ℝ} {R S : Finset α}

/-- Record the outer deletion from G to U in H, leaving the previously
pruned rows and columns unchanged. -/
def recordLoss (H G U : α → α → ℝ) (x y : α) := H x y - (G x y - U x y)

omit [Fintype α] [DecidableEq α] in
theorem recordLoss_le (h : ∀ x y, U x y ≤ G x y) (H : α → α → ℝ) (x y : α) :
    recordLoss H G U x y ≤ H x y := sub_le_self _ (sub_nonneg.mpr (h x y))

omit [DecidableEq α] in
theorem recordLoss_bound (hh : Bounds w H) (hg : Bounds w G) (hu : Bounds w U)
    (hgh : ∀ x y, G x y ≤ H x y) (hug : ∀ x y, U x y ≤ G x y) :
    Bounds w (recordLoss H G U) where
  hw := hh.hw
  nonneg x y := sub_nonneg.mpr ((sub_le_self _ (hu.nonneg _ _)).trans (hgh _ _))
  symm x y := by rw [recordLoss, recordLoss, hh.symm x y, hg.symm x y, hu.symm x y]
  row x := (avg_le hh.hw (fun y _ => recordLoss_le hug H x y)).trans (hh.row x)

omit [DecidableEq α] in
theorem recordLoss_mass (w : ℝ) (H G U : α → α → ℝ) :
    edges w (recordLoss H G U) univ univ =
      edges w H univ univ - (edges w G univ univ - edges w U univ univ) := by
  unfold edges deg recordLoss
  simp only [avg_sub]

theorem recordLoss_survivors (hrs : R ⊆ S) (H U : α → α → ℝ) :
    survivors (recordLoss H (survivors H R) U) S = survivors U S := by
  funext x y
  unfold recordLoss survivors cut
  split
  · rename_i hs
    have hxr := mem_sdiff.mpr ⟨mem_univ x, fun hx => (mem_sdiff.mp hs.1).2 (hrs hx)⟩
    have hyr := mem_sdiff.mpr ⟨mem_univ y, fun hy => (mem_sdiff.mp hs.2).2 (hrs hy)⟩
    simp only [ite_eq_left (And.intro hxr hyr)]; ring
  · rfl

/-- A stable graph after at most E total mass of outer edge deletions. -/
structure State (w d b E : ℝ) (T G : α → α → ℝ) (R : Finset α) : Prop where
  small : mass w R ≤ b
  sharp : d * mass w R ≤ 8 * E
  witness : ∃ H, Bounds w H ∧ (∀ x y, H x y ≤ T x y) ∧
    edges w T univ univ - edges w H univ univ ≤ E ∧ Charged w d T H R ∧
    (∀ x ∉ R, deg w T x R + (deg w T x univ - deg w H x univ) ≤ d / 2) ∧
    G = survivors H R

theorem State.initial (ht : Bounds w T) (hd : 0 ≤ d) (hb : 0 ≤ b) :
    State w d b 0 T T ∅ := by
  refine ⟨by simpa [mass] using hb, by simp [mass], T, ht, fun _ _ => le_rfl, by simp, ?_, ?_, ?_⟩
  · intro x hx
    simp at hx
  · intro x _
    simp [deg]; linarith
  · funext x y
    simp [survivors, cut]

theorem State.bounds (st : State w d b E T G R) : Bounds w G := by
  obtain ⟨H, hh, _, _, _, _, rfl⟩ := st.witness
  exact hh.survivors R

theorem State.le (st : State w d b E T G R) (x y : α) : G x y ≤ T x y := by
  obtain ⟨H, hh, hle, _, _, _, rfl⟩ := st.witness
  exact (cut_le hh _ x y).trans (hle x y)

theorem State.loss (st : State w d b E T G R) :
    edges w T univ univ - edges w G univ univ ≤ E + 2 * mass w R := by
  obtain ⟨H, hh, _, he, _, _, rfl⟩ := st.witness
  linarith [survivor_edges_loss hh R]

theorem State.degree (st : State w d b E T G R) (ht : Bounds w T)
    {x : α} (hx : x ∉ R) (s : Finset α) :
    deg w T x s - d / 2 ≤ deg w G x (s \ R) := by
  obtain ⟨H, hh, hle, _, _, hc, rfl⟩ := st.witness
  rw [deg_survivors_sdiff]
  linarith [survivor_degree ht hh hle hx (hc x hx) s]

theorem State.paths (st : State w d b E T G R) (ht : Bounds w T)
    {A : Finset α} {σ β β' : ℝ} (hp : PathBound w T A σ β)
    (hb : β' + 4 * (E + 2 * b) ≤ β) :
    PathBound w G (A \ R) σ β' :=
  hp.thin ht st.bounds st.le sdiff_subset (by linarith [st.loss, st.small])

/-- One arbitrary outer deletion followed by pruning. The estimate is
charged against the fixed initial kernel at the new cumulative budget E+e. -/
theorem State.update (st : State w d b E T G R) (ht : Bounds w T)
    (hcomp : Majorant w C ε T) (hu : Bounds w U) (hug : ∀ x y, U x y ≤ G x y)
    (he : edges w G univ univ - edges w U univ univ ≤ e)
    (hb : Budget w C ε d b (E + e)) :
    ∃ S : Finset α, R ⊆ S ∧ State w d b (E + e) T (survivors U S) S := by
  obtain ⟨H, hh, hle, hmass, hc, _, hg⟩ := st.witness
  have hgh : ∀ x y, G x y ≤ H x y := by
    rw [hg]
    exact cut_le hh _
  let H' := recordLoss H G U
  have hh' : Bounds w H' := recordLoss_bound hh st.bounds hu hgh hug
  have hle' : ∀ x y, H' x y ≤ T x y :=
    fun x y => (recordLoss_le hug H x y).trans (hle x y)
  have hmass' : edges w T univ univ - edges w H' univ univ ≤ E + e := by
    unfold H'
    rw [recordLoss_mass]
    linarith
  have hc' : Charged w d T H' R := hc.mono ht.hw (recordLoss_le hug H)
  obtain ⟨S,hrs,hcs,hs,hsharp,hd⟩ := hc'.close ht hcomp hle' hmass' hb st.small
  refine ⟨S, hrs, hs, hsharp, H', hh', hle', hmass', hcs, hd, ?_⟩
  unfold H'
  rw [hg, recordLoss_survivors hrs]

end Chowla.Paths
end
end

-- Chowla.Paths.Design
/-! # A layered subgraph stable under arbitrary cumulative deletions -/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} [Fintype α] [DecidableEq α]
  {w C ε t d b E σ β : ℝ} {T G : α → α → ℝ}
  {U W R : Finset α} {V : ℕ → Finset α}

/-- An interface for the next lift. V 0 is the union of two designated sets,
one of which has many length-four paths. New vertices in each of the next
four layers have substantial degree into the preceding layer. -/
structure Design (w : ℝ) (T : α → α → ℝ) (U W : Finset α) (V : ℕ → Finset α)
    (t d σ β : ℝ) : Prop where
  bounds : Bounds w T
  dpos : 0 < d
  small : d ≤ t
  start : V 0 = U ∪ W
  nested : Monotone V
  support : ∀ x y, 0 < T x y → x ∈ V 4 ∧ y ∈ V 4
  left : t ≤ mass w U
  right : t ≤ mass w W
  toRight : ∀ x ∈ U, t ≤ deg w T x W
  toLeft : ∀ x ∈ W, t ≤ deg w T x U
  new : ∀ i < 4, ∀ x ∈ (V (i+1) \ V i), d ≤ deg w T x (V i)
  paths : PathBound w T U σ β

theorem Design.minimum (h : Design w T U W V t d σ β) {x : α} (hx : x ∈ V 4) :
    d ≤ deg w T x (V 4) := by
  have hdeg (i : ℕ) (hi : i ≤ 4) (hy : x ∈ V i) : d ≤ deg w T x (V 4) := by
    induction i with
    | zero =>
      rw [h.start] at hy
      have hsub : U ∪ W ⊆ V 4 := by rw [← h.start]; exact h.nested (Nat.zero_le _)
      rcases mem_union.mp hy with hu | hw
      · exact h.small.trans ((h.toRight x hu).trans
          (h.bounds.deg_mono x (subset_union_right.trans hsub)))
      · exact h.small.trans ((h.toLeft x hw).trans
          (h.bounds.deg_mono x (subset_union_left.trans hsub)))
    | succ i ih =>
      by_cases hprev : x ∈ V i
      · exact ih (Nat.le_of_succ_le hi) hprev
      · exact (h.new i hi x (mem_sdiff.mpr ⟨hy, hprev⟩)).trans
          (h.bounds.deg_mono x (h.nested (Nat.le_of_succ_le hi)))
  exact hdeg 4 le_rfl hx

theorem Design.edge_mass (h : Design w T U W V t d σ β) :
    t ^ 2 ≤ edges w T univ univ := by
  have hm := min_degree_mass h.bounds h.toRight
  rw [sq]
  exact ((mul_le_mul_of_nonneg_left h.left (h.dpos.le.trans h.small)).trans hm).trans
    (h.bounds.edges_mono (subset_univ _) (subset_univ _))

/-- Take the induced graph on the fourth layer. -/
theorem build_design (ht : Bounds w T) (hm : mass w (univ : Finset α) ≤ 2)
    (hd : 0 < d) (hdt : d ≤ t) (hdb : 32 * d ≤ β)
    (hu : t ≤ mass w U) (hw : t ≤ mass w W)
    (hud : ∀ x ∈ U, t ≤ deg w T x W) (hwd : ∀ x ∈ W, t ≤ deg w T x U)
    (hp : PathBound w T U σ β) :
    Design w (cut T (layer w T d (U ∪ W) 4)) U W (layer w T d (U ∪ W))
      t d σ (3 * β / 4) := by
  let L := layer w T d (U ∪ W)
  have hL : Monotone L := layer_mono _ _ _ _
  have hU : U ⊆ L 4 := subset_union_left.trans (layer_init _ _ _ _ _)
  have hW : W ⊆ L 4 := subset_union_right.trans (layer_init _ _ _ _ _)
  refine ⟨ht.cut _, hd, hdt, rfl, hL, ?_, hu, hw, ?_, ?_, ?_,
    hp.layers ht hm hd.le hdb subset_union_left⟩
  · intro x y hxy
    unfold cut at hxy
    split at hxy
    · assumption
    · exact False.elim ((lt_irrefl _) hxy)
  · intro x hx
    rw [deg_cut (hU hx) hW]; exact hud x hx
  · intro x hx
    rw [deg_cut (hW hx) hU]; exact hwd x hx
  · intro i hi x hx
    have hx' : x ∈ L 4 := hL hi (mem_sdiff.mp hx).1
    rw [deg_cut hx' (hL (Nat.le_of_succ_le hi))]
    exact layer_new hx

omit [Fintype α] in
theorem mass_removed (w : ℝ) (hw : 0 ≤ w) (U R : Finset α) :
    mass w U - mass w R ≤ mass w (U \ R) := by
  have hs := mass_sdiff (inter_subset_left (s₁ := U) (s₂ := R)) w
  have hi : U \ (U ∩ R) = U \ R := by
    ext x
    simp only [mem_sdiff, mem_inter]
    constructor
    · exact fun h => ⟨h.1, fun hy => h.2 ⟨h.1,hy⟩⟩
    · exact fun h => ⟨h.1, fun hy => h.2 hy.2⟩
  rw [hi] at hs
  linarith [mass_mono hw (show U ∩ R ⊆ R from inter_subset_right)]

theorem State.supp (h : State w d b E T G R) {x y : α} (hp : 0 < G x y) :
    x ∉ R ∧ y ∉ R := by
  obtain ⟨H,_,_,_,_,_,hg⟩ := h.witness
  rw [hg, survivors, cut] at hp
  split at hp
  · rename_i he
    exact ⟨(mem_sdiff.mp he.1).2,(mem_sdiff.mp he.2).2⟩
  · exact False.elim ((lt_irrefl _) hp)

/-- All original designated degree conditions persist on the surviving sets.
There is just one path-loss estimate against the original graph. -/
theorem Design.survive (h : Design w T U W V t d σ (3 * β / 4)) (st : State w d b E T G R)
    (hb : 2 * b ≤ t) (he : 16 * (E + 2 * b) ≤ β) :
    Design w G (U \ R) (W \ R) (fun i => V i \ R) (t / 2) (d / 2) σ (β / 2) := by
  refine ⟨st.bounds, by linarith [h.dpos], by linarith [h.small], ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, st.paths h.bounds h.paths (by linarith)⟩
  · rw [h.start, union_sdiff_distrib]
  · intro i j hij x hx
    exact mem_sdiff.mpr ⟨h.nested hij (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
  · intro x y hxy
    have hs := h.support x y (hxy.trans_le (st.le x y))
    have hr := st.supp hxy
    exact ⟨mem_sdiff.mpr ⟨hs.1,hr.1⟩, mem_sdiff.mpr ⟨hs.2,hr.2⟩⟩
  · linarith [mass_removed w h.bounds.hw U R, h.left, st.small]
  · linarith [mass_removed w h.bounds.hw W R, h.right, st.small]
  · intro x hx
    obtain ⟨hU,hx'⟩ := mem_sdiff.mp hx
    linarith [h.toRight x hU, st.degree h.bounds hx' W, h.small]
  · intro x hx
    obtain ⟨hW,hx'⟩ := mem_sdiff.mp hx
    linarith [h.toLeft x hW, st.degree h.bounds hx' U, h.small]
  · intro i hi x hx
    obtain ⟨hmem,hn⟩ := mem_sdiff.mp hx
    obtain ⟨hV,hx'⟩ := mem_sdiff.mp hmem
    have hnn : x ∉ V i := fun hx'' => hn (mem_sdiff.mpr ⟨hx'',hx'⟩)
    linarith [h.new i hi x (mem_sdiff.mpr ⟨hV,hnn⟩), st.degree h.bounds hx' (V i)]

end Chowla.Paths
end
end

-- Chowla.Paths.Reaches
/-! # Reachability by walks of bounded length -/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} {T : α → α → ℝ} {S : Finset α} {x y : α} {n : ℕ}

/-- The vertex can be reached in at most n steps along positive entries of T. -/
def Reaches (T : α → α → ℝ) (S : Finset α) : ℕ → α → Prop
  | 0, x => x ∈ S
  | n+1, x => Reaches T S n x ∨ ∃ y, Reaches T S n y ∧ 0 < T y x

theorem Reaches.more (h : Reaches T S n x) : Reaches T S (n+1) x := Or.inl h

theorem Reaches.step (h : Reaches T S n x) (he : 0 < T x y) :
    Reaches T S (n+1) y := Or.inr ⟨x,h,he⟩

theorem Reaches.start (T : α → α → ℝ) (hx : x ∈ S) : Reaches T S 0 x := hx

theorem Reaches.mono (h : Reaches T S n x) {m : ℕ} (hn : n ≤ m) :
    Reaches T S m x := by
  induction hn with
  | refl => exact h
  | step _ ih => exact ih.more

end Chowla.Paths
end
end

-- Chowla.Paths.Trace
/-! # Spectral truncation of the edge kernel

The proof of the diagonal estimate pairs the row inequality directly with
the diagonal itself. This gives the stronger absorption condition using r⁴.
-/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} [Fintype α] {w C ε r : ℝ} {T : α → α → ℝ}

theorem row_sq (h : Bounds w T) (f : α → ℝ) (x : α) :
    step w T f x ^ 2 ≤ step w T (fun y => f y ^ 2) x := by
  have hn (y : α) : 0 ≤ T x y * f y ^ 2 := mul_nonneg (h.nonneg _ _) (sq_nonneg _)
  have hc : step w T f x ^ 2 ≤ deg w T x univ * step w T (fun y => f y ^ 2) x :=
    avg_cauchy (fun _ _ => h.nonneg _ _) (fun _ _ => hn _) fun _ _ => by ring_nf; exact le_rfl
  exact hc.trans (mul_le_of_le_one_left (avg_nonneg h.hw fun _ _ => hn _) (h.row x))

namespace Frame
variable [DecidableEq α] (F : Frame w T)

/-- Spectral weights after retaining both signs of the large spectrum. -/
def keep (r : ℝ) (i : α) : ℝ := if r ≤ |F.val i| then F.val i else 0

def energy (r : ℝ) : ℝ := ∑ i, F.keep r i ^ 2

def g (r : ℝ) := diagonalMass F.e (F.keep r)

theorem g_nn (r : ℝ) (x : α) : 0 ≤ F.g r x := diagonalMass_nonneg _ _ _

theorem energy_nn (r : ℝ) : 0 ≤ F.energy r := sum_nonneg fun _ _ => sq_nonneg _

theorem g_mean (r : ℝ) : avg w univ (F.g r) = ∑ i, |F.keep r i| := by
  unfold g diagonalMass
  simp only [avg_sum, mul_avg]
  apply sum_congr rfl
  intro i _
  have he := F.unit i
  rw [dot_sq] at he
  rw [he, mul_one]

theorem g_mean_le (r : ℝ) : r * avg w univ (F.g r) ≤ F.energy r := by
  rw [g_mean, mul_sum]
  apply sum_le_sum
  intro i _
  unfold keep
  split
  · rename_i hi
    have he := mul_le_mul_of_nonneg_right hi (abs_nonneg (F.val i))
    simpa only [← sq, sq_abs] using he
  · simp

theorem g_lower (h : Bounds w T) (hr : 0 ≤ r) (x : α) :
    r ^ 2 * F.g r x ≤ step w T (F.g r) x := by
  unfold g diagonalMass step
  simp only [mul_sum, avg_sum]
  apply sum_le_sum
  intro i _
  have h1 := row_sq h (F.e i) x
  rw [F.eigen, mul_pow] at h1
  unfold step at h1
  unfold keep
  split
  · rename_i hi
    have h2 : r ^ 2 ≤ F.val i ^ 2 := by simpa using pow_le_pow_left₀ hr hi 2
    have h3 := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right h2 (sq_nonneg (F.e i x))).trans h1) (abs_nonneg (F.val i))
    rw [mul_left_comm]
    refine h3.trans_eq ?_
    rw [← mul_avg]
    exact avg_congr fun _ _ => mul_left_comm _ _ _
  · simp

theorem g_estimate (h : Bounds w T) (hm : Majorant w C ε T) (hr : 0 ≤ r)
    (he : 2 * ε ≤ r ^ 2) :
    r ^ 4 * dot w univ (F.g r) (F.g r) ≤ 2 * C * F.energy r ^ 2 := by
  have h1 : r ^ 2 * dot w univ (F.g r) (F.g r) ≤ form w T univ univ (F.g r) (F.g r) := by
    rw [form_step, dot, dot, ← mul_avg]
    apply avg_le h.hw
    intro x _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (F.g_lower h hr x) (F.g_nn _ _)
  have h2 := h1.trans (hm.weighted h.hw _ (F.g_nn _))
  have h3 : r ^ 2 * dot w univ (F.g r) (F.g r) ≤ 2 * C * avg w univ (F.g r) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right he (dot_nonneg h.hw univ (F.g r))]
  have h4 := pow_le_pow_left₀ (mul_nonneg hr (avg_nonneg h.hw (fun _ _ => F.g_nn r _)))
    (F.g_mean_le r) 2
  linarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg r),
    mul_le_mul_of_nonneg_left h4 (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hm.nonneg)]

theorem keep_pair (r : ℝ) :
    total w (fun x y => T x y * diag F.e (F.keep r) x y) univ univ = F.energy r := by
  rw [total_diag_prod]
  apply sum_congr rfl
  intro i _
  rw [F.eig_form]
  unfold keep
  split <;> ring

theorem energy_estimate (h : Bounds w T) (hcomp : Majorant w C ε T)
    (hm : mass w (univ : Finset α) ≤ 2) (r : ℝ) :
    F.energy r ^ 2 ≤ 2 * (C * F.energy r + ε * dot w univ (F.g r) (F.g r)) := by
  let J := diag F.e (F.keep r)
  have hp : ∀ x ∈ (univ : Finset α), ∀ y ∈ (univ : Finset α), 0 ≤ T x y * J x y ^ 2 :=
    fun _ _ _ _ => mul_nonneg (h.nonneg _ _) (sq_nonneg _)
  have hc := total_cauchy (T := fun x y => T x y * J x y) (F := T) h.hw
    (fun _ _ _ _ => h.nonneg _ _) hp (fun _ _ _ _ => by ring_nf; exact le_rfl)
  have hm' : total w T univ univ ≤ 2 := (h.edges_mass univ univ).trans hm
  have hj := hcomp.diag_sq h.hw F.e (F.keep r)
  rw [F.diag_sq] at hj
  rw [← F.keep_pair r]
  conv_rhs => rw [F.keep_pair r]
  exact hc.trans (mul_le_mul hm' hj (total_nonneg h.hw hp) (by norm_num))

/-- Uniform trace bound for the kernel of the truncated square. -/
theorem energy_le (h : Bounds w T) (hcomp : Majorant w C ε T)
    (hm : mass w (univ : Finset α) ≤ 2) (hr : 0 < r)
    (he : 2 * ε ≤ r ^ 2) (he' : 8 * C * ε ≤ r ^ 4) :
    F.energy r ≤ 4 * C := by
  have h1 := F.g_estimate h hcomp hr.le he
  have h2 : 4 * ε * dot w univ (F.g r) (F.g r) ≤ F.energy r ^ 2 := by
    apply le_of_mul_le_mul_left _ (pow_pos hr 4)
    linarith [mul_le_mul_of_nonneg_left h1 hcomp.eps,
      mul_le_mul_of_nonneg_right he' (sq_nonneg (F.energy r))]
  have h3 := F.energy_estimate h hcomp hm r
  by_contra! h4
  have hp : 0 < F.energy r := lt_trans (by linarith [hcomp.Cpos]) h4
  linarith [mul_lt_mul_of_pos_right h4 hp]

end Frame

end Chowla.Paths
end
end

-- Chowla.Paths.Tail
/-! # The truncated two-step kernel on arbitrary rectangles -/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} {w r : ℝ} {T : α → α → ℝ}

theorem dot_mono (hw : 0 ≤ w) {s t : Finset α} (hs : s ⊆ t) (f : α → ℝ) :
    dot w s f f ≤ dot w t f f :=
  avg_mono hw hs fun _ _ => mul_self_nonneg _

theorem dot_sq_unit (w : ℝ) (s : Finset α) :
    dot w s (fun _ => 1) (fun _ => 1) = mass w s := by simp [dot]

namespace Frame
variable [Fintype α] [DecidableEq α] (F : Frame w T)

def K (r : ℝ) := diag F.e (fun i => F.keep r i ^ 2)

def a (r : ℝ) (x : α) := 1 + F.K r x x

theorem K_symm (r : ℝ) (x y : α) : F.K r x y = F.K r y x := diag_symm _ _ _ _

theorem trace_K (r : ℝ) : avg w univ (fun x => F.K r x x) = F.energy r :=
  F.diag_trace _

theorem mean_a (r : ℝ) :
    avg w univ (F.a r) = mass w (univ : Finset α) + F.energy r := by
  unfold a
  rw [avg_add, avg_const, mul_one, F.trace_K]

theorem K_diag (r : ℝ) (x : α) : 0 ≤ F.K r x x :=
  sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (mul_self_nonneg _)

theorem a_ge (r : ℝ) (x : α) : 1 ≤ F.a r x := le_add_of_nonneg_right (F.K_diag r x)

theorem a_pos (r : ℝ) (x : α) : 0 < F.a r x := zero_lt_one.trans_le (F.a_ge r x)

theorem K_sq (r : ℝ) (x y : α) : F.K r x y ^ 2 ≤ F.a r x * F.a r y := by
  refine le_trans (b := F.K r x x * F.K r y y) ?_
    (mul_le_mul (le_add_of_nonneg_left zero_le_one) (le_add_of_nonneg_left zero_le_one)
      (F.K_diag _ y) (F.a_pos _ x).le)
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun _ _ => mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
  · exact fun _ _ => mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
  · intro i _
    exact le_of_eq (by ring)

theorem K_le (r : ℝ) (x y : α) : F.K r x y ≤ F.a r x * F.a r y := by
  have hp := one_le_mul_of_one_le_of_one_le (F.a_ge r x) (F.a_ge r y)
  nlinarith [F.K_sq r x y]

theorem parseval_set (s : Finset α) (f : α → ℝ) :
    ∑ i, dot w s (F.e i) f ^ 2 = dot w s f f := by
  have h := F.parseval (fun x => ind s x * f x) (fun x => ind s x * f x)
  rw [dot_ind_self] at h
  simpa only [dot_ind_mul, sq] using h

theorem tail_eq (r : ℝ) :
    (fun x y => two w T x y - F.K r x y) =
      diag F.e (fun i => F.val i ^ 2 - F.keep r i ^ 2) := by
  rw [F.two_eq]
  funext x y
  simp only [K, diag, sub_mul, sum_sub_distrib]

theorem tail_coef (r : ℝ) (i : α) :
    |F.val i ^ 2 - F.keep r i ^ 2| ≤ r ^ 2 := by
  unfold keep
  split
  · simpa using sq_nonneg r
  · rename_i hi
    have h := pow_le_pow_left₀ (abs_nonneg (F.val i)) (le_of_not_ge hi) 2
    simpa only [zero_pow (by decide : 2 ≠ 0), sub_zero, abs_of_nonneg (sq_nonneg (F.val i)),
      sq_abs] using h

/-- The estimate also applies to signed integrands on disjoint subsets. -/
theorem tail_form (r : ℝ) (s t : Finset α) (f g : α → ℝ) :
    |form w (fun x y => two w T x y - F.K r x y) s t f g| ≤
      r ^ 2 / 2 * (dot w s f f + dot w t g g) := by
  rw [F.tail_eq, form_diag, ← F.parseval_set s f, ← F.parseval_set t g, ← sum_add_distrib,
    mul_sum]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
  intro i _
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right (F.tail_coef r i) (abs_nonneg _)).trans ?_
  generalize dot w s (F.e i) f = b
  generalize dot w t (F.e i) g = c
  have he : |b * c| ≤ (b ^ 2 + c ^ 2) / 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (b + c), sq_nonneg (b - c)]
  linarith [mul_le_mul_of_nonneg_left he (sq_nonneg r)]

theorem K_mass (r : ℝ) (s : Finset α) :
    edges w (two w T) s s - r ^ 2 * mass w s ≤ edges w (F.K r) s s := by
  have h := F.tail_form r s s (fun _ => 1) (fun _ => 1)
  rw [form_sub, form_ones, form_ones, dot_sq_unit] at h
  linarith [(le_abs_self _).trans h]

theorem dot_div_a (hw : 0 ≤ w) (r : ℝ) (i : α) (s : Finset α) :
    dot w s (fun x => F.e i x / F.a r x) (fun x => F.e i x / F.a r x) ≤ 1 := by
  refine le_trans ?_ ((dot_mono hw (subset_univ s) (F.e i)).trans_eq (F.unit _))
  apply avg_le hw
  intro x _
  rw [div_mul_div_comm]
  exact div_le_self (mul_self_nonneg _) (one_le_mul_of_one_le_of_one_le (F.a_ge _ _) (F.a_ge _ _))

theorem tail_weighted (hw : 0 ≤ w) (r : ℝ) (s t : Finset α) :
    total w (fun x y => (F.K r x y - two w T x y) *
      (F.K r x y / (F.a r x * F.a r y))) s t ≤ r ^ 2 * F.energy r := by
  let u := fun i x => F.e i x / F.a r x
  let c := fun i => F.keep r i ^ 2
  have hdiag (x y : α) : F.K r x y / (F.a r x * F.a r y) = diag u c x y := by
    unfold K diag
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    unfold u c
    rw [div_mul_div_comm, ← mul_div_assoc, div_eq_mul_inv]
  simp_rw [hdiag]
  rw [total_diag_prod, energy, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_comm (r ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have ht := F.tail_form r s t (u i) (u i)
  rw [form_sub] at ht ⊢
  have h1 : dot w s (u i) (u i) + dot w t (u i) (u i) ≤ 2 := by
    linarith [show dot w s (u i) (u i) ≤ 1 from F.dot_div_a hw r i s,
      show dot w t (u i) (u i) ≤ 1 from F.dot_div_a hw r i t]
  linarith [(abs_le.mp ht).1, mul_le_mul_of_nonneg_left h1 (sq_nonneg r)]

end Frame
end Chowla.Paths
end
end
