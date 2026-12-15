import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C005Clusters
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C007Paths
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C010Law

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Clusters.Propagate
/-! # Radii and size thresholds for one lifting round

The size at stage (i,j) allows i strong moves and j weak moves.
The seventh weak move checks an edge between reached vertices.
-/

noncomputable section
noncomputable section
open Finset Chowla.Lift
open scoped Classical
namespace Chowla.Clusters.Frame

variable {α : Type*} (F : Frame α)
variable {C σ θ ξ m : ℝ} {i j : ℕ}

def radii (C : ℝ) : ℕ → ℝ
  | 0 => C
  | i+1 => F.nextRadius (radii C i)

@[simp] lemma radii_zero (C : ℝ) : F.radii C 0 = C := rfl

lemma radii_succ (C : ℝ) (i : ℕ) : F.radii C (i+1) = F.nextRadius (F.radii C i) := rfl

lemma radii_ge (hC : 0 ≤ C) (i : ℕ) : C ≤ F.radii C i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact ih.trans (F.le_nextRadius (hC.trans ih))

lemma radii_mono (hC : 0 ≤ C) : Monotone (F.radii C) :=
  monotone_nat_of_le_succ fun i => F.le_nextRadius (hC.trans (F.radii_ge hC i))

lemma grow_mono {R : ℝ} (h : C ≤ R) : F.grow C ≤ F.grow R :=
  mul_le_mul_of_nonneg_left h (by positivity)

lemma outer_mono {R : ℝ} (h : C ≤ R) : F.outer C ≤ F.outer R :=
  F.grow_mono (F.grow_mono h)

def weak : ℝ := F.N ^ ((-1 : ℝ)/10000)

def size (σ θ : ℝ) (i j : ℕ) : ℝ := σ * F.N * (θ/2)^i * (F.weak/2)^j

@[simp] lemma size_zero (σ θ : ℝ) : F.size σ θ 0 0 = σ * F.N := by simp [size]

lemma size_strong (σ θ : ℝ) (i j : ℕ) :
    F.size σ θ (i+1) j = θ * F.size σ θ i j / 2 := by unfold size; rw [pow_succ]; ring

lemma size_weak (σ θ : ℝ) (i j : ℕ) :
    F.size σ θ i (j+1) = F.weak * F.size σ θ i j / 2 := by unfold size; rw [pow_succ]; ring

/-- The chosen prime label at x lies in a sufficiently large cluster. -/
def reached (r : ℕ) (C m : ℝ) (x : α) : Prop :=
  ∃ S, F.Cluster C S ∧ (x,r) ∈ S ∧ m ≤ (S.card : ℝ)

/-- Simultaneous numeric hypotheses at one terminal radius. -/
structure Ready (C σ θ : ℝ) : Prop where
  hC : 1/10 ≤ C
  hN : 1 ≤ F.N
  hbig : 2 ≤ F.N ^ ((3 : ℝ)/10000)
  hsmall : F.Small (F.grow (F.outer (F.radii C 11)))
  hwidth : (2 : ℝ) * width (F.outer (F.radii C 11)) < F.N^((989 : ℝ)/1000)
  hσ : F.weak ≤ σ
  hθ : F.weak ≤ θ
  upper : θ ≤ 1

variable [Fintype α] [DecidableEq α]

/-- The two movement conditions on retained edges at a single radius. -/
def Gate (E E' : Edges α) (V : Finset α) (r : ℕ) (ξ C : ℝ) : Prop :=
  ∃ K, F.Covers C F.threshold K ∧
    ∀ ⦃x y p q⦄, x ∈ V → y ∈ V → (p,q) ∈ E' x y →
      (p,q) ∈ E x y ∧ (x,y,p,q) ∉ F.exceptional (F.outer C) r F.cutoff ∧
      ∀ S ∈ K, (x,r) ∈ S → ξ * S.card ≤ ((useful E p q S).card : ℝ)

end Chowla.Clusters.Frame
end
end

-- Chowla.Clusters.Loss
/-! # The numerical losses in four strong and seven weak moves -/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Clusters.Frame.Ready

variable {α : Type*} {F : Frame α} {C σ θ : ℝ} {i j : ℕ}

lemma pos (h : F.Ready C σ θ) : 0 < F.N := zero_lt_one.trans_le h.hN

lemma weak_pos (h : F.Ready C σ θ) : 0 < F.weak := Real.rpow_pos_of_pos h.pos _

lemma weak_one (h : F.Ready C σ θ) : F.weak ≤ 1 := h.hθ.trans h.upper

lemma theta_pos (h : F.Ready C σ θ) : 0 < θ := h.weak_pos.trans_le h.hθ

lemma nonneg (h : F.Ready C σ θ) : 0 ≤ C := (by norm_num : (0:ℝ) ≤ 1/10).trans h.hC

lemma radius (h : F.Ready C σ θ) (i : ℕ) : 1/10 ≤ F.radii C i :=
  h.hC.trans (F.radii_ge h.nonneg i)

lemma small (h : F.Ready C σ θ) (hi : i ≤ 11) :
    F.Small (F.grow (F.outer (F.radii C i))) :=
  F.small_mono (F.grow_mono (F.outer_mono (F.radii_mono h.nonneg hi))) h.hsmall

lemma width_lt (h : F.Ready C σ θ) (hi : i ≤ 11) :
    (2 : ℝ) * width (F.outer (F.radii C i)) < F.N^((989 : ℝ)/1000) :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (width_mono (F.outer_mono (F.radii_mono h.nonneg hi)))) (by norm_num))
    h.hwidth

lemma big (h : F.Ready C σ θ) : 8 ≤ F.N ^ ((28 : ℝ)/1000) := by
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h.hbig 3
  rw [← Real.rpow_mul_natCast h.pos.le] at he
  calc
    _ = (2:ℝ)^3 := by norm_num
    _ ≤ _ := he
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h.hN (by norm_num)

lemma weak_half (h : F.Ready C σ θ) : F.N ^ ((-4:ℝ)/10000) ≤ F.weak/2 := by
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  refine (mul_le_mul_of_nonneg_left h.hbig (Real.rpow_nonneg h.pos.le _)).trans ?_
  rw [← Real.rpow_add h.pos, show (-4:ℝ)/10000 + 3/10000 = -1/10000 by norm_num]
  exact le_rfl

lemma lower (h : F.Ready C σ θ) (hi : i ≤ 4) (hj : j ≤ 7) :
    F.N ^ ((995 : ℝ)/1000) ≤ F.size σ θ i j := by
  have hN := h.pos
  let z := F.N ^ ((-4 : ℝ)/10000)
  have hz : 0 ≤ z := Real.rpow_nonneg h.pos.le _
  have hz' : z ≤ θ/2 := h.weak_half.trans (div_le_div_of_nonneg_right h.hθ (by norm_num))
  have hθ := h.theta_pos
  have hσ := h.weak_pos.trans_le h.hσ
  have hw := h.weak_pos
  have hi' : (i : ℝ) ≤ 4 := by exact_mod_cast hi
  have hj' : (j : ℝ) ≤ 7 := by exact_mod_cast hj
  calc
    _ ≤ F.weak * F.N * z^i * z^j := by
      unfold weak z
      rw [← Real.rpow_mul_natCast hN.le, ← Real.rpow_mul_natCast hN.le,
        show F.N^((-1:ℝ)/10000) * F.N = F.N^((-1:ℝ)/10000 + 1) by
          rw [Real.rpow_add hN, Real.rpow_one],
        ← Real.rpow_add hN, ← Real.rpow_add hN]
      exact Real.rpow_le_rpow_of_exponent_le h.hN (by linarith only [hi',hj'])
    _ ≤ _ := by
      unfold size
      apply mul_le_mul _ (pow_le_pow_left₀ hz h.weak_half j) (by positivity) (by positivity)
      apply mul_le_mul _ (pow_le_pow_left₀ hz hz' i) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right h.hσ hN.le

lemma large (h : F.Ready C σ θ) (hi : i ≤ 4) (hj : j ≤ 7) :
    F.N ^ ((99 : ℝ)/100) ≤ F.size σ θ i j :=
  (Real.rpow_le_rpow_of_exponent_le h.hN (by norm_num : (99:ℝ)/100 ≤ 995/1000)).trans
    (h.lower hi hj)

lemma sufficient (h : F.Ready C σ θ) (hi : i ≤ 4) (hj : j ≤ 7) :
    F.N ^ ((989 : ℝ)/1000) ≤ F.size σ θ i j :=
  (Real.rpow_le_rpow_of_exponent_le h.hN (by norm_num : (989:ℝ)/1000 ≤ 99/100)).trans
    (h.large hi hj)

lemma size_pos (h : F.Ready C σ θ) (i j : ℕ) : 0 < F.size σ θ i j := by
  have hθ := h.theta_pos
  have hσ := h.weak_pos.trans_le h.hσ
  have hw := h.weak_pos
  have hn := h.pos
  unfold size
  positivity

lemma width_threshold (h : F.Ready C σ θ) : 2 * width (F.radii C 11) ≤ F.threshold := by
  have hc := h.nonneg.trans (F.radii_ge h.nonneg 11)
  have ht := Real.rpow_le_rpow_of_exponent_le h.hN (by norm_num : (989:ℝ)/1000 ≤ 99/100)
  have hk : (2 : ℝ) * width (F.radii C 11) ≤ F.threshold :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (width_mono (F.le_outer hc))) (by norm_num)).trans
      (h.hwidth.le.trans (ht.trans (Nat.le_ceil _)))
  exact_mod_cast hk

end Chowla.Clusters.Frame.Ready
end
end

-- Chowla.Clusters.Reach
/-! # Transport through the four strong and six weak graph steps -/

noncomputable section
noncomputable section
open Finset Chowla.Lift
namespace Chowla.Clusters.Frame

variable {α : Type*} [Fintype α] [DecidableEq α] (F : Frame α)
variable {C σ θ ξ m m' : ℝ} {V S : Finset α} {E E' Es Ew : Edges α}
variable {T Ts Tw : α → α → ℝ} {i p q r n : ℕ} {x y : α}

/-- A selected edge suffices for a matched pair of clusters, without
any restriction on the route used to reach the source. -/
theorem matched_at (h : F.Ready C σ θ) (he : F.Respects E)
    (hi : i ≤ 10) (hg : F.Gate E E' V r ξ (F.radii C i))
    (hξ : 0 ≤ ξ) (hm : F.N^((99:ℝ)/100) ≤ m)
    (hm' : F.N^((989:ℝ)/1000) ≤ m') (hstep : m' = ξ*m/2)
    (hx : x ∈ V) (hy : y ∈ V) (hxy : (p,q) ∈ E' x y)
    (hr : F.reached r (F.radii C i) m x) :
    F.Matched E r p q x y (F.radii C (i+1)) m' := by
  obtain ⟨K,hK,hg⟩ := hg
  obtain ⟨hxy',hgood,huse⟩ := hg hx hy hxy
  obtain ⟨A,hA,hz,hsize⟩ := hr
  have hpos : 0 ≤ F.N^((989:ℝ)/1000) := Real.rpow_nonneg h.pos.le _
  have hij : i ≤ 11 := by omega
  rw [hstep, radii_succ]
  exact F.step he (h.radius i) (h.small hij) h.big (h.width_lt hij) hxy'
    hgood hK huse hξ hm (by linarith) hA hz hsize

/-- Propagation in a graph of positive transitions, allowing a vertex to
remain fixed at any step. -/
theorem propagate_segment {a : ℕ} {m : ℕ → ℝ}
    (h : F.Ready C σ θ) (he : F.Respects E)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) (hlen : a+n ≤ 11)
    (hg : ∀ i < n, F.Gate E E' V r ξ (F.radii C (a+i)))
    (ht : ∀ ⦃x y⦄, 0 < T x y → Link E' V x y)
    (hl : ∀ i ≤ n, F.N^((99:ℝ)/100) ≤ m i)
    (hm : ∀ i < n, m (i+1) = ξ * m i / 2)
    (hstart : ∀ x ∈ S, F.reached r (F.radii C a) (m 0) x)
    (hx : Paths.Reaches T S n x) :
    F.reached r (F.radii C (a+n)) (m n) x := by
  induction n generalizing x with
  | zero => exact hstart x hx
  | succ n ih =>
    have hn : n < n+1 := Nat.lt_succ_self n
    have hprev : ∀ y, Paths.Reaches T S n y → F.reached r (F.radii C (a+n)) (m n) y :=
      fun _ hy => ih (by omega) (fun i hi => hg i (by omega))
        (fun i hi => hl i (by omega)) (fun i hi => hm i (by omega)) hy
    rcases hx with hx | ⟨y,hy,hxy⟩
    · obtain ⟨A,hA,hz,hsize⟩ := hprev x hx
      have hm0 := (Real.rpow_nonneg h.pos.le _).trans (hl n hn.le)
      have hdecr : m (n+1) ≤ m n := by
        rw [hm n hn]
        linarith only [mul_le_mul_of_nonneg_right hξ' hm0,hm0]
      exact ⟨A,F.cluster_relax hA (F.radii_mono h.nonneg (by omega)),hz,hdecr.trans hsize⟩
    · obtain ⟨hyV,hxV,⟨p,q⟩,hE⟩ := ht hxy
      have hlow := (Real.rpow_le_rpow_of_exponent_le h.hN
        (by norm_num : (989:ℝ)/1000 ≤ 99/100)).trans (hl (n+1) le_rfl)
      obtain ⟨_,B,_,hB,_,hz,_,hsize,_⟩ := F.matched_at h he (by omega : a+n ≤ 10)
        (hg n hn) hξ (hl n hn.le) hlow (hm n hn) hyV hxV hE (hprev y hy)
      exact ⟨B,hB,hz,hsize⟩

/-- A four-step strong route followed by a six-step weak route. -/
theorem propagate (h : F.Ready C σ θ) (he : F.Respects E)
    (hgs : ∀ i < 4, F.Gate E Es V r θ (F.radii C i))
    (hgw : ∀ i < 6, F.Gate E Ew V r F.weak (F.radii C (4+i)))
    (hs : ∀ ⦃x y⦄, 0 < Ts x y → Link Es V x y)
    (hw : ∀ ⦃x y⦄, 0 < Tw x y → Link Ew V x y)
    (hstart : ∀ x ∈ S, F.reached r C (σ*F.N) x)
    (hx : ∃ y, Paths.Reaches Ts S 4 y ∧ Paths.Reaches Tw {y} 6 x) :
    F.reached r (F.radii C 10) (F.size σ θ 4 6) x := by
  obtain ⟨y, hy, hx⟩ := hx
  have hfirst : F.reached r (F.radii C 4) (F.size σ θ 4 0) y := by
    exact F.propagate_segment (a := 0) (m := fun i => F.size σ θ i 0) h he
      h.theta_pos.le h.upper (by decide) (fun i hi => by simpa using hgs i hi) hs
      (fun _ hi => h.large hi (by decide)) (fun _ _ => F.size_strong _ _ _ _)
      (fun z hz => by simpa using hstart z hz) hy
  exact F.propagate_segment (a := 4) (m := fun j => F.size σ θ 4 j) h he
    h.weak_pos.le h.weak_one (by decide) hgw hw
    (fun j hj => h.large le_rfl (by omega)) (fun _ _ => F.size_weak _ _ _ _)
    (fun z hz => (mem_singleton.mp hz).symm ▸ hfirst) hx

/-- The seventh weak step retains matching preimages for the comparison
of the two chosen roots. -/
theorem matched_last (h : F.Ready C σ θ) (he : F.Respects E)
    (hg : F.Gate E Ew V r F.weak (F.radii C 10))
    (hx : x ∈ V) (hy : y ∈ V) (hxy : (p,q) ∈ Ew x y)
    (hr : F.reached r (F.radii C 10) (F.size σ θ 4 6) x) :
    F.Matched E r p q x y (F.radii C 11) (F.size σ θ 4 7) :=
  F.matched_at h he le_rfl hg h.weak_pos.le (h.large le_rfl (by decide))
    (h.sufficient le_rfl le_rfl) (F.size_weak σ θ 4 6) hx hy hxy hr

/-- Simultaneous root estimate against every terminal cluster. -/
theorem root_last (h : F.Ready C σ θ)
    (hreg : F.Regular (F.radii C 11) F.threshold (x,r))
    (hr : F.reached r (F.radii C 10) (F.size σ θ 4 6) x) :
    ∃ β : ℝ, Near ((r : ℝ)^F.d * β - F.φ x) 0 ∧
      ∀ T : Finset (Pt α), F.Cluster (F.radii C 11) T →
        F.size σ θ 4 7 ≤ (T.card : ℝ) → (x,r) ∈ T →
        ∀ v ∈ T, Near ((v.2 : ℝ)^F.d * β - F.φ v.1)
          (F.grow (F.outer (F.radii C 11)) / (F.H * F.Q^F.d)) := by
  obtain ⟨S,hS,hs,hsize⟩ := hr
  have hS' := F.cluster_relax hS (F.radii_mono h.nonneg (by decide : 10 ≤ 11))
  have hm := F.threshold_le.mpr ((h.large le_rfl (by decide : 6 ≤ 7)).trans hsize)
  obtain ⟨β,hβ,ha⟩ := F.regular_root hreg h.hsmall h.width_threshold hS' hm hs
  refine ⟨β,hβ,?_⟩
  intro T hT ht hz
  exact ha T hT (F.threshold_le.mpr ((h.large le_rfl le_rfl).trans ht)) hz

end Chowla.Clusters.Frame
end
end

-- Chowla.Clusters.Frequency
/-! # Exact compatibility of the lifted frequencies

A matched pair of clusters supplies a second label for each edge.
Coprimality then preserves the sharp original coefficient 1/10 while
raising the scale by the d-th power of the marked prime.
-/

noncomputable section
noncomputable section
open Finset Chowla.Lift
namespace Chowla.Clusters.Frame

variable {α : Type*} (F : Frame α) {C σ θ : ℝ}
variable {p q r s : ℕ} {E Ew : Edges α} {x y : α}

/-- Lifted frame, with unchanged positions, labels and degree. -/
def lifted (r : ℕ) (hr : r ∈ F.P) (β : α → ℝ) : Frame α :=
  { F with H := (r : ℝ)^F.d * F.H, φ := β, hH := mul_pos (pow_pos (F.label_pos hr) _) F.hH }

lemma edge_zoom {b c ε : ℝ} (h : F.D (1/10) (x,p) (y,q))
    (hx : Near ((s : ℝ)^F.d * b - F.φ x) ε)
    (hy : Near ((s : ℝ)^F.d * c - F.φ y) ε) :
    Near ((s : ℝ)^F.d * ((q : ℝ)^F.d * b - (p : ℝ)^F.d * c))
      ((q : ℝ)^F.d * ε + (p : ℝ)^F.d * ε + (1/10)/F.H) := by
  have he := ((hx.pow_mul q F.d).sub (hy.pow_mul p F.d)).add h.2
  convert he using 1
  dsimp only
  ring

/-- Use an exact root at the marked label and an approximate root at a
second label, with no loss in the marked error after division. -/
lemma edge_compat {x' y' : α} {b c : ℝ} (he : F.Respects E)
    (hC : 1/10 ≤ C) (hs : F.Small C) (hr : r ∈ F.P) (hs' : s ∈ F.P) (hne : r ≠ s)
    (hxy : (p,q) ∈ E x y) (hxy' : (p,q) ∈ E x' y')
    (hx : Near ((r : ℝ)^F.d * b - F.φ x) 0)
    (hy : Near ((r : ℝ)^F.d * c - F.φ y) 0)
    (hx' : Near ((s : ℝ)^F.d * b - F.φ x') (C / (F.H * F.Q^F.d)))
    (hy' : Near ((s : ℝ)^F.d * c - F.φ y') (C / (F.H * F.Q^F.d))) :
    Near ((q : ℝ)^F.d * b - (p : ℝ)^F.d * c) (1 / (10 * ((r : ℝ)^F.d * F.H))) := by
  have hbase := F.edge_zoom (he hxy).2.2 hx hy
  rw [mul_zero,mul_zero,zero_add,zero_add] at hbase
  have hother := F.edge_zoom (he hxy').2.2 hx' hy'
  have h₁ : (1/10)/F.H ≤ F.scale * (C/F.H) :=
    (div_le_div_of_nonneg_right hC F.hH.le).trans
      (le_mul_of_one_le_left (div_nonneg (by linarith) F.hH.le) F.scale_ge)
  have h₂ (t : ℕ) (ht : t ∈ F.P) :
      (t : ℝ)^F.d * (C / (F.H * F.Q^F.d)) ≤ F.scale * (C/F.H) := by
    have hε : 0 ≤ C/F.H := div_nonneg (by linarith) F.hH.le
    rw [div_mul_eq_div_div]
    apply mul_le_mul (F.power_le ht) (div_le_self hε (one_le_pow₀ F.hQ))
      (div_nonneg hε (pow_pos F.Qpos _).le) (zero_le_one.trans F.scale_ge)
  have h₃ : 0 ≤ F.scale * (C/F.H) := hbase.nonneg.trans h₁
  have h₄ : (1/10)/F.H ≤ F.err C := by unfold err; linarith
  have h₅ := add_le_add (add_le_add (h₂ q (he hxy).2.1) (h₂ p (he hxy).1)) h₁
  have h₆ := F.unzoom hr hs' hne hs h₄
    (h₅.trans (le_of_eq (by unfold err; ring))) hbase hother
  convert h₆ using 1
  rw [mul_comm ((r : ℝ)^F.d) F.H, div_mul_eq_div_div, div_mul_eq_div_div]

/-- The chosen lift serves all final clusters through the point. -/
def Serves (C σ θ : ℝ) (r : ℕ) (x : α) (b : ℝ) : Prop :=
  ∀ T : Finset (Pt α), F.Cluster (F.radii C 11) T →
    F.size σ θ 4 7 ≤ (T.card : ℝ) → (x,r) ∈ T →
    ∀ v ∈ T, Near ((v.2 : ℝ)^F.d * b - F.φ v.1)
      (F.grow (F.outer (F.radii C 11)) / (F.H * F.Q^F.d))

lemma matched_other (h : F.Ready C σ θ)
    (hm : F.Matched E r p q x y (F.radii C 11) (F.size σ θ 4 7))
    {b c : ℝ} (hb : F.Serves C σ θ r x b) (hc : F.Serves C σ θ r y c) :
    ∃ s ∈ F.P, r ≠ s ∧ ∃ x' y', (p,q) ∈ E x' y' ∧
      Near ((s : ℝ)^F.d * b - F.φ x') (F.grow (F.outer (F.radii C 11)) / (F.H * F.Q^F.d)) ∧
      Near ((s : ℝ)^F.d * c - F.φ y') (F.grow (F.outer (F.radii C 11)) / (F.H * F.Q^F.d)) := by
  obtain ⟨A,B,hA,hB,hx,hy,ha,hb',hpre⟩ := hm
  have hsize := F.threshold_le.mpr ((h.large le_rfl le_rfl).trans hb')
  obtain ⟨u,hu,-,v,hv,-,hne⟩ := strong_iff.mp (F.strong_self hB h.width_threshold hsize)
  have hother : ∃ w ∈ B, r ≠ w.2 := by
    by_cases he : r = u.2
    · exact ⟨v,hv,he ▸ hne⟩
    exact ⟨u,hu,he⟩
  obtain ⟨w,hw,hr⟩ := hother
  obtain ⟨x',hx',he⟩ := hpre w hw
  exact ⟨w.2,hB.1 w hw,hr,x',w.1,he,hb A hA ha hx _ hx',hc B hB hb' hy w hw⟩

variable [Fintype α] [DecidableEq α] {V W : Finset α}

/-- Frequency comparison on the reached subgraph. Outside W we may choose
any exact root, so the first identity holds at every vertex. -/
theorem frequency_lift (h : F.Ready C σ θ) (he : F.Respects E)
    (hr : r ∈ F.P) (hg : F.Gate E Ew V r F.weak (F.radii C 10)) (hw : W ⊆ V)
    (hreg : ∀ x ∈ W, F.Regular (F.radii C 11) F.threshold (x,r))
    (hreach : ∀ x ∈ W, F.reached r (F.radii C 10) (F.size σ θ 4 6) x) :
    ∃ β : α → ℝ, (∀ x, Near ((r : ℝ)^F.d * β x - F.φ x) 0) ∧
      ∀ ⦃x y p q⦄, x ∈ W → y ∈ W → (p,q) ∈ Ew x y →
        Near ((q : ℝ)^F.d * β x - (p : ℝ)^F.d * β y) (1 / (10 * ((r : ℝ)^F.d * F.H))) := by
  have hchoose (x : α) : ∃ b : ℝ, Near ((r : ℝ)^F.d * b - F.φ x) 0 ∧
      (x ∈ W → F.Serves C σ θ r x b) := by
    by_cases hx : x ∈ W
    · obtain ⟨b,hb,ht⟩ := F.root_last h (hreg _ hx) (hreach _ hx)
      exact ⟨b,hb,fun _ => ht⟩
    · refine ⟨F.φ x / (r : ℝ)^F.d, Near.of_eq 0 ?_, fun h' => (hx h').elim⟩
      rw [mul_div_cancel₀ _ (pow_pos (F.label_pos hr) _).ne', sub_self, Int.cast_zero]
  let β x := Classical.choose (hchoose x)
  have hβ (x) : Near ((r : ℝ)^F.d * β x - F.φ x) 0 ∧ (x ∈ W → F.Serves C σ θ r x (β x)) :=
    Classical.choose_spec (hchoose x)
  refine ⟨β,fun x => (hβ x).1,?_⟩
  intro x y p q hx hy hxy
  have hm := F.matched_last h he hg (hw hx) (hw hy) hxy (hreach x hx)
  obtain ⟨s,hs,hne,x',y',hxy',hx',hy'⟩ :=
    F.matched_other h hm ((hβ x).2 hx) ((hβ y).2 hy)
  have h₁ := h.radius 11
  have h₂ := h₁.trans (F.le_outer (by linarith))
  have h₃ := h₂.trans (F.le_grow (by linarith))
  have hxy₀ := (hg.choose_spec.2 (hw hx) (hw hy) hxy).1
  exact F.edge_compat he h₃ h.hsmall hr hs hne hxy₀ hxy' (hβ x).1 (hβ y).1 hx' hy'

/-- Any subgraph of the weak graph supported on the reached set admits
the next frame with its original positions and sharp edge bound. -/
theorem respects_lift {E' : Edges α} (h : F.Ready C σ θ) (he : F.Respects E)
    (hr : r ∈ F.P) (hg : F.Gate E Ew V r F.weak (F.radii C 10)) (hw : W ⊆ V)
    (hreg : ∀ x ∈ W, F.Regular (F.radii C 11) F.threshold (x,r))
    (hreach : ∀ x ∈ W, F.reached r (F.radii C 10) (F.size σ θ 4 6) x)
    (hsub : ∀ ⦃x y p q⦄, (p,q) ∈ E' x y → x ∈ W ∧ y ∈ W ∧ (p,q) ∈ Ew x y) :
    ∃ β : α → ℝ, (∀ x, Near ((r : ℝ)^F.d * β x - F.φ x) 0) ∧
      (F.lifted r hr β).Respects E' := by
  obtain ⟨β,hβ,hphase⟩ := F.frequency_lift h he hr hg hw hreg hreach
  refine ⟨β,hβ,?_⟩
  intro x y p q hxy
  obtain ⟨hx,hy,hxy'⟩ := hsub hxy
  obtain ⟨hp,hq,hpos,-⟩ := he (hg.choose_spec.2 (hw hx) (hw hy) hxy').1
  refine ⟨hp,hq,hpos,?_⟩
  have ha := hphase hx hy hxy'
  rw [div_mul_eq_div_div] at ha
  exact ha

end Chowla.Clusters.Frame
end
end

-- Chowla.Clusters.Uniform
/-! # Uniform constants over the bounded family of radii and repeated lifts -/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Clusters.Frame

variable {α : Type*} (F : Frame α) {C R σ θ : ℝ} {i r : ℕ}

lemma packConst_mono (h : C ≤ R) : F.packConst C ≤ F.packConst R := by
  unfold packConst
  exact Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (width_mono h))
      (Nat.pow_le_pow_left (width_mono (mul_le_mul_of_nonneg_left (F.outer_mono h)
        (by norm_num))) _)) (width_mono (F.outer_mono h))

lemma moveConst_mono (h : C ≤ R) : moveConst C ≤ moveConst R := by
  unfold moveConst
  exact Nat.mul_le_mul (width_mono (mul_le_mul_of_nonneg_left h (by norm_num)))
    (Nat.add_le_add (Nat.pow_le_pow_left (width_mono h) _) (Nat.pow_le_pow_left (width_mono h) _))

lemma width_lt_pack : 2 * width (F.outer C) < F.packConst C := by
  have he : 1 ≤ width C := width_pos C
  have ha : 1 ≤ width (2*F.outer C) := width_pos _
  have h₁ : 4 ≤ 4 * width C := by omega
  have h₂ : 1 ≤ (width (2*F.outer C))^2 := one_le_pow₀ ha
  have h₃ : 4 ≤ 4 * width C * (width (2*F.outer C))^2 :=
    h₁.trans (Nat.le_mul_of_pos_right _ h₂)
  exact Nat.mul_lt_mul_of_pos_right (by omega) (width_pos _)

/-- Width is automatic once the terminal packing bound fits the
available N^0.96 power. -/
theorem ready_of_height (hC : 1/10 ≤ C) (hN : 1 ≤ F.N)
    (hbig : 2 ≤ F.N ^ ((3 : ℝ)/10000))
    (hH : F.Q^(3*F.d) ≤ F.H)
    (hQ : 6 * ((2 : ℝ)^F.d)^2 * F.grow (F.outer (F.radii C 11)) < F.Q^F.d)
    (hk : (F.packConst (F.radii C 11) : ℝ) ≤ F.N^((96 : ℝ)/100))
    (hσ : F.weak ≤ σ) (hθ : F.weak ≤ θ) (hu : θ ≤ 1) : F.Ready C σ θ := by
  refine ⟨hC,hN,hbig,F.small_of_height hH hQ,?_,hσ,hθ,hu⟩
  have ht : (2:ℝ) * width (F.outer (F.radii C 11)) < F.packConst (F.radii C 11) := by
    exact_mod_cast F.width_lt_pack
  exact ht.trans_le (hk.trans (Real.rpow_le_rpow_of_exponent_le hN (by norm_num)))

lemma lifted_radii (hr : r ∈ F.P) (β : α → ℝ) (C : ℝ) (i : ℕ) :
    (F.lifted r hr β).radii C i = F.radii C i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [radii_succ,radii_succ,ih]
    rfl

lemma lifted_height (hr : r ∈ F.P) (β : α → ℝ) :
    F.H ≤ (F.lifted r hr β).H :=
  le_mul_of_one_le_left F.hH.le (one_le_pow₀ (F.hQ.trans (F.band r hr).1))

lemma small_lifted (hr : r ∈ F.P) (β : α → ℝ) (hC : 0 ≤ C) (h : F.Small C) :
    (F.lifted r hr β).Small C := by
  have hq := F.Qpos
  change 2*(2*F.Q)^F.d * (3*(2*F.Q)^F.d * (C / (F.lifted r hr β).H)) < 1
  apply lt_of_le_of_lt _ h
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left hC F.hH (F.lifted_height hr β)) (by positivity)) (by positivity)

variable {F}

lemma Ready.lift (h : F.Ready C σ θ) (hr : r ∈ F.P) (β : α → ℝ) :
    (F.lifted r hr β).Ready C σ θ := by
  refine ⟨h.hC,h.hN,h.hbig,?_,?_,h.hσ,h.hθ,h.upper⟩
  · rw [lifted_radii]
    have hC := h.nonneg.trans (F.radii_ge h.nonneg 11)
    exact F.small_lifted hr β (F.grow_nonneg (hC.trans (F.le_outer hC))) h.hsmall
  · rw [lifted_radii]
    exact h.hwidth

variable [Fintype α] [DecidableEq α]

/-- One cover at each required radius, with an exceptional-point constant
independent of the round and of the index of that radius. -/
theorem Ready.cover (h : F.Ready C σ θ)
    (hk : (F.packConst (F.radii C 11) : ℝ) ≤ F.N^((96 : ℝ)/100)) (hi : i ≤ 11) :
    ∃ K bad, F.Covers (F.radii C i) F.threshold K ∧ bad ⊆ F.pool ∧
      (∀ z ∉ bad, F.Regular (F.radii C i) F.threshold z) ∧
      (∑ T ∈ K, T.card) ≤ 3 * Fintype.card α * F.P.card ∧
      (bad.card : ℝ) ≤ (F.packConst (F.radii C 11) : ℝ) * Fintype.card α * F.N^((4 : ℝ)/100) := by
  have hc := h.nonneg.trans (F.radii_ge h.nonneg i)
  have hs := F.small_mono (F.le_grow (hc.trans (F.le_outer hc))) (h.small hi)
  have hl : (F.packConst (F.radii C i) : ℝ) ≤ (F.packConst (F.radii C 11) : ℝ) :=
    Nat.cast_le.mpr (F.packConst_mono (F.radii_mono h.nonneg hi))
  have hw : (2 : ℝ) * width (F.radii C i) ≤ F.N^((99 : ℝ)/100) :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (width_mono (F.le_outer hc))) (by norm_num)).trans
      ((h.width_lt hi).le.trans (Real.rpow_le_rpow_of_exponent_le h.hN (by norm_num)))
  obtain ⟨K,bad,hK,hb,hr,hsize,he⟩ := F.covering_power hc hs h.hN (hl.trans hk) hw
  exact ⟨K,bad,hK,hb,hr,hsize,he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)) (Real.rpow_nonneg h.pos.le _))⟩

/-- A single movement-exception constant is sufficient at all cover radii. -/
theorem Ready.exceptions (h : F.Ready C σ θ) (hr : r ∈ F.P) (hi : i ≤ 11) :
    ((F.exceptional (F.outer (F.radii C i)) r F.cutoff).card : ℝ) ≤
      2 * (moveConst (F.outer (F.radii C 11)) : ℝ) * Fintype.card α * F.N^((105 : ℝ)/100) := by
  have hc := h.nonneg.trans (F.radii_ge h.nonneg i)
  have hd := hc.trans (F.le_outer hc)
  have hs := F.small_mono (F.le_grow hd) (h.small hi)
  apply (F.exceptional_power hr hs hd).trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg h.pos.le _)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (moveConst_mono (F.outer_mono (F.radii_mono h.nonneg hi)))) (by norm_num)

end Chowla.Clusters.Frame
end
end

-- Chowla.Swap.Division
/-! # Counting divisibility slices of positive prefixes -/

noncomputable section

open Finset
namespace Chowla.Swap

/-- Sum on a divisibility slice after division by the divisor. -/
lemma sum_dvd_div (N d : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range N, if d ∣ i + 1 then f ((i + 1) / d) else 0) =
      ∑ i ∈ range (N / d), f (i + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    by_cases hd : d ∣ N + 1
    · rw [ite_eq_left hd, Nat.succ_div_of_dvd hd, sum_range_succ]
    · rw [ite_eq_right hd, Nat.succ_div_of_not_dvd hd, add_zero]

/-- The exact count on an initial segment, with the natural quotient on the right. -/
lemma sum_dvd (N d : ℕ) :
    (∑ i ∈ range N, if d ∣ i + 1 then (1 : ℝ) else 0) = ((N / d : ℕ) : ℝ) := by
  simpa using sum_dvd_div N d (fun _ => 1)

/-- A pair of distinct prime labels singles out multiples of their product. -/
lemma sum_dvd_pair (N : ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (∑ i ∈ range N, (if p ∣ i + 1 then (1 : ℝ) else 0) *
      (if q ∣ i + 1 then (1 : ℝ) else 0)) = ((N / (p * q) : ℕ) : ℝ) := by
  rw [← sum_dvd]
  refine sum_congr rfl fun i _ => ?_
  have hd : p * q ∣ i + 1 ↔ p ∣ i + 1 ∧ q ∣ i + 1 :=
    ⟨fun h => ⟨(dvd_mul_right p q).trans h, (dvd_mul_left q p).trans h⟩,
      fun h => ((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases hpi : p ∣ i + 1 <;> by_cases hqi : q ∣ i + 1 <;> simp [hd, hpi, hqi]

end Chowla.Swap
end

-- Chowla.Swap.Moments
/-! # Prime divisor counts in the ordinary law

The finite count of multiples gives the pair covariance. Centering
the divisor count leaves only the diagonal in its second moment.
-/

noncomputable section

noncomputable section
open Filter Finset Chowla.Law
open scoped Topology

namespace Chowla.Swap

/-- Rounding error in the count of multiples. -/
lemma abs_sum_dvd_sub (N : ℕ) {d : ℕ} (hd : 0 < d) :
    |(∑ i ∈ range N, if d ∣ i + 1 then (1 : ℝ) else 0) - (N : ℝ) / d| ≤ 1 := by
  rw [sum_dvd]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hup : ((N / d : ℕ) : ℝ) * d ≤ N := by exact_mod_cast Nat.div_mul_le_self N d
  have hlo : (N : ℝ) < (((N / d : ℕ) : ℝ) + 1) * d := by
    rw [add_mul, one_mul]
    exact_mod_cast Nat.lt_div_mul_add hd
  exact abs_le.mpr ⟨by linarith [(div_lt_iff₀ hd').mpr hlo],
    by linarith [(le_div_iff₀ hd').mpr hup]⟩

/-- The asymptotic density of multiples on an initial segment of length bX. -/
lemma tendsto_dvd (b : ℕ) {d : ℕ} (hd : 0 < d) :
    Tendsto (raw b (fun _ n => if d ∣ n then (1 : ℝ) else 0))
      atTop (𝓝 ((b : ℝ) * (d : ℝ)⁻¹)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun X => norm_nonneg _)) ?_
    tendsto_inv_atTop_nhds_zero_nat
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hX
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  have hx : (b : ℝ) * (d : ℝ)⁻¹ = (((b * X : ℕ) : ℝ) / d) / X := by
    rw [Nat.cast_mul, div_right_comm, mul_div_cancel_right₀ _ hX'.ne', div_eq_mul_inv]
  rw [Real.norm_eq_abs, raw, hx, ← sub_div, abs_div, Nat.abs_cast, ← one_div]
  exact div_le_div_of_nonneg_right (abs_sum_dvd_sub (b * X) hd) hX'.le

variable (u : Cut) (b : ℕ)

lemma bdd_dvd (d : ℕ) : Bdd fun _ n => if d ∣ n then (1 : ℝ) else 0 := by
  refine ⟨1, fun _ n => ?_⟩
  by_cases h : d ∣ n <;> simp [h]

lemma I_dvd {d : ℕ} (hd : 0 < d) :
    I u b (fun _ n => if d ∣ n then (1 : ℝ) else 0) = b * (d : ℝ)⁻¹ :=
  tendsto_nhds_unique (tendsto_I u b (bdd_dvd d)) ((tendsto_dvd b hd).mono_left u.large)

lemma I_dvd_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    I u b (fun _ n => (if p ∣ n then (1 : ℝ) else 0) * (if q ∣ n then 1 else 0)) =
    (b : ℝ) * (p : ℝ)⁻¹ * (q : ℝ)⁻¹ +
      if p = q then (b : ℝ) * ((p : ℝ)⁻¹ - ((p : ℝ)⁻¹)^2) else 0 := by
  by_cases h : p = q
  · subst q
    have he (n : ℕ) : (if p ∣ n then (1 : ℝ) else 0) * (if p ∣ n then 1 else 0) =
        if p ∣ n then (1 : ℝ) else 0 := by split <;> simp
    simp only [he, I_dvd u b hp.pos, ↓reduceIte]
    ring
  · have he : raw b (fun _ n => (if p ∣ n then (1 : ℝ) else 0) *
        (if q ∣ n then 1 else 0)) = raw b (fun _ n => if p * q ∣ n then (1 : ℝ) else 0) := by
      funext X
      simp only [raw, sum_dvd_pair (b * X) hp hq h, sum_dvd]
    rw [ite_eq_right h, add_zero, I, he, ← I, I_dvd u b (Nat.mul_pos hp.pos hq.pos),
      Nat.cast_mul, mul_inv, mul_assoc]

/-- Covariance vanishes for distinct prime labels. -/
lemma I_dvd_cov {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    I u b (fun _ n => ((if p ∣ n then (1 : ℝ) else 0) - (p : ℝ)⁻¹) *
      ((if q ∣ n then 1 else 0) - (q : ℝ)⁻¹)) =
      if p = q then (b : ℝ) * ((p : ℝ)⁻¹ - ((p : ℝ)⁻¹)^2) else 0 := by
  have he (x y a c : ℝ) : (x - a) * (y - c) = x*y - x*c - a*y + a*c := by ring
  have xp := bdd_dvd p
  have xq := bdd_dvd q
  have ap := bdd_const ((p : ℝ)⁻¹)
  have aq := bdd_const ((q : ℝ)⁻¹)
  simp only [he]
  rw [I_add u b (((xp.mul xq).sub (xp.mul aq)).sub (ap.mul xq)) (ap.mul aq),
    I_sub u b ((xp.mul xq).sub (xp.mul aq)) (ap.mul xq),
    I_sub u b (xp.mul xq) (xp.mul aq), I_dvd_pair u b hp hq,
    I_mul_const u b xp, I_const_mul u b _ xq, I_dvd u b hp.pos, I_dvd u b hq.pos,
    I_const]
  ring

lemma bdd_dvd_count (a : Finset ℕ) :
    Bdd fun _ n => ∑ p ∈ a, if p ∣ n then (1 : ℝ) else 0 :=
  bdd_sum a (fun p _ n => if p ∣ n then (1 : ℝ) else 0) (fun p _ => bdd_dvd p)

/-- Exact variance of a finite count of distinct prime divisors. -/
theorem I_prime_variance (a : Finset ℕ) (ha : ∀ p ∈ a, p.Prime) :
    I u b (fun _ n => ((∑ p ∈ a, if p ∣ n then (1 : ℝ) else 0) -
      (∑ p ∈ a, (p : ℝ)⁻¹))^2) =
      ∑ p ∈ a, (b : ℝ) * ((p : ℝ)⁻¹ - ((p : ℝ)⁻¹)^2) := by
  let F : ℕ → Obs := fun p _ n => (if p ∣ n then (1 : ℝ) else 0) - (p : ℝ)⁻¹
  have hf (p : ℕ) : Bdd (F p) := (bdd_dvd p).sub (bdd_const _)
  have hfg (p q : ℕ) : Bdd (fun X n => F p X n * F q X n) := (hf p).mul (hf q)
  simp only [← sum_sub_distrib, sq, sum_mul_sum]
  rw [I_sum u b a (fun p X n => ∑ q ∈ a, F p X n * F q X n)
    (fun p _ => bdd_sum a (fun q X n => F p X n * F q X n) (fun q _ => hfg p q))]
  refine sum_congr rfl fun p hp => ?_
  rw [I_sum u b a (fun q X n => F p X n * F q X n) (fun q _ => hfg p q)]
  calc
    _ = ∑ q ∈ a, if p = q then (b : ℝ) * ((p : ℝ)⁻¹ - ((p : ℝ)⁻¹)^2) else 0 :=
      sum_congr rfl fun q hq => I_dvd_cov u b (ha p hp) (ha q hq)
    _ = _ := by simp [hp, sq]

theorem I_prime_variance_le (a : Finset ℕ) (ha : ∀ p ∈ a, p.Prime) :
    I u b (fun _ n => ((∑ p ∈ a, if p ∣ n then (1 : ℝ) else 0) -
      (∑ p ∈ a, (p : ℝ)⁻¹))^2) ≤ (b : ℝ) * (∑ p ∈ a, (p : ℝ)⁻¹) := by
  rw [I_prime_variance u b a ha, mul_sum]
  exact sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (Nat.cast_nonneg b)

end Chowla.Swap
end
end

-- Chowla.Swap.Pairs
/-! # Disjoint pairs of comparable primes and rational swaps

Greedily take the least remaining prime and pair it if possible. Skipping
a prime at least doubles the least possible size of the next one, so the
total lost reciprocal mass is bounded by a geometric series.
-/

noncomputable section

namespace Chowla.Swap
private theorem primes_large_sum (B n : ℕ) :
    ∃ t : Finset ℕ, (∀ p ∈ t, p.Prime ∧ B < p) ∧
      (n : ℝ) / 2 ≤ ∑ p ∈ t, (p : ℝ)⁻¹ := by
  induction n generalizing B with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ n ih =>
    let k := B + 1
    let s := (4 ^ (k.primesBelow.card + 1)).succ.primesBelow \ k.primesBelow
    have hs (p : ℕ) (hp : p ∈ s) : p.Prime ∧ B < p := by
      obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hp
      have hprime := (Nat.mem_primesBelow.mp h₁).2
      exact ⟨hprime, Nat.lt_of_not_ge fun h =>
        h₂ (Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le h, hprime⟩)⟩
    have hsum : (1 : ℝ) / 2 ≤ ∑ p ∈ s, (p : ℝ)⁻¹ := by
      simpa only [one_div, s] using one_half_le_sum_primes_ge_one_div k
    obtain ⟨t, ht, hmass⟩ := ih (max B (s.sup id))
    have hdisj : Disjoint s t := by
      refine Finset.disjoint_left.mpr ?_
      intro p hp hp'
      have hsup : p ≤ s.sup id := Finset.le_sup (f := id) hp
      exact ((ht p hp').2.not_ge) (hsup.trans (le_max_right _ _))
    refine ⟨s ∪ t, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_union.mp hp with h | h
      · exact hs p h
      · exact ⟨(ht p h).1, (le_max_left _ _).trans_lt (ht p h).2⟩
    · rw [Finset.sum_union hdisj, Nat.cast_succ]
      linarith

/-- A finite greedy matching. A skipped minimum `p` leaves only entries
greater than `2 * p`, so its cost is covered by the change in the final term. -/
private theorem select_pairs (t : Finset ℕ) (C : ℕ) (hC : 0 < C)
    (hmin : ∀ p ∈ t, C ≤ p) :
    ∃ s : Finset (ℕ × ℕ),
      (∀ a ∈ s, a.1 ∈ t ∧ a.2 ∈ t ∧ a.1 < a.2 ∧ a.2 ≤ 2 * a.1) ∧
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b →
        Disjoint ({a.1, a.2} : Finset ℕ) {b.1, b.2}) ∧
      (∑ p ∈ t, (p : ℝ)⁻¹) ≤ 2 * (∑ a ∈ s, (a.1 : ℝ)⁻¹) + 2 * (C : ℝ)⁻¹ := by
  induction t using Finset.strongInductionOn generalizing C with
  | _ t ih =>
    by_cases ht : t.Nonempty
    · let p := t.min' ht
      have hp : p ∈ t := t.min'_mem ht
      have hp0 := hC.trans_le (hmin p hp)
      by_cases hpair : ∃ q ∈ t.erase p, q ≤ 2 * p
      · obtain ⟨q, hq, hle⟩ := hpair
        have hqt := Finset.mem_of_mem_erase hq
        have hlt : p < q := lt_of_le_of_ne (t.min'_le q hqt) (Finset.mem_erase.mp hq).1.symm
        let u := (t.erase p).erase q
        have hu : u ⊂ t :=
          Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset _ _) (Finset.erase_ssubset hp)
        obtain ⟨s, hs, hd, hm⟩ := ih u hu C hC (fun r hr => hmin r (hu.1 hr))
        have avoids (a : ℕ × ℕ) (ha : a ∈ s) :
            Disjoint ({p, q} : Finset ℕ) {a.1, a.2} := by
          refine Finset.disjoint_left.mpr ?_
          intro x hx hx'
          have hxu : x ∈ u := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
            rcases hx' with rfl | rfl
            · exact (hs a ha).1
            · exact (hs a ha).2.1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with h | h
          · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hxu)).1 h
          · exact (Finset.mem_erase.mp hxu).1 h
        have hnew : (p, q) ∉ s := fun h =>
          Finset.notMem_erase p t (Finset.mem_of_mem_erase (hs (p, q) h).1)
        refine ⟨insert (p, q) s, ?_, ?_, ?_⟩
        · intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact ⟨hp, hqt, hlt, hle⟩
          · exact ⟨hu.1 (hs a ha).1, hu.1 (hs a ha).2.1, (hs a ha).2.2⟩
        · intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with rfl | ha <;>
            rcases Finset.mem_insert.mp hb with rfl | hb
          · exact (hab rfl).elim
          · exact avoids b hb
          · exact (avoids a ha).symm
          · exact hd a ha b hb hab
        · rw [← t.add_sum_erase _ hp, ← (t.erase p).add_sum_erase _ hq, Finset.sum_insert hnew]
          have hweight : (q : ℝ)⁻¹ ≤ (p : ℝ)⁻¹ :=
            inv_anti₀ (by positivity) (by exact_mod_cast hlt.le)
          dsimp only
          unfold u at hm
          linarith only [hm, hweight]
      · have hnext (q : ℕ) (hq : q ∈ t.erase p) : 2 * p ≤ q :=
          le_of_not_ge fun h => hpair ⟨q, hq, h⟩
        obtain ⟨s, hs, hd, hm⟩ :=
          ih (t.erase p) (Finset.erase_ssubset hp) (2 * p) (by positivity) hnext
        refine ⟨s, ?_, hd, ?_⟩
        · intro a ha
          exact ⟨Finset.mem_of_mem_erase (hs a ha).1, Finset.mem_of_mem_erase (hs a ha).2.1,
            (hs a ha).2.2⟩
        · rw [← t.add_sum_erase _ hp]
          have hweight : (p : ℝ)⁻¹ ≤ (C : ℝ)⁻¹ :=
            inv_anti₀ (by positivity) (by exact_mod_cast hmin p hp)
          rw [Nat.cast_mul, Nat.cast_ofNat, mul_inv_rev] at hm
          linarith only [hm, hweight]
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
      refine ⟨∅, by simp, by simp, ?_⟩
      rw [Finset.sum_empty, Finset.sum_empty]
      positivity

/-- There are disjoint comparable prime pairs beyond any threshold whose
smaller members have arbitrarily large total reciprocal mass. -/
theorem exists_prime_pairs (B : ℕ) (K : ℝ) :
    ∃ s : Finset (ℕ × ℕ),
      (∀ a ∈ s, Nat.Prime a.1 ∧ Nat.Prime a.2 ∧ B < a.1 ∧ a.1 < a.2 ∧ a.2 ≤ 2 * a.1) ∧
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b →
        Disjoint ({a.1, a.2} : Finset ℕ) {b.1, b.2}) ∧
      K ≤ ∑ a ∈ s, (a.1 : ℝ)⁻¹ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * K + 4)
  obtain ⟨t, ht, hmass⟩ := primes_large_sum B n
  obtain ⟨s, hs, hd, hm⟩ := select_pairs t 1 Nat.one_pos (fun p hp => (ht p hp).1.pos)
  refine ⟨s, ?_, hd, ?_⟩
  · intro a ha
    obtain ⟨hp, hq, hlt, hle⟩ := hs a ha
    exact ⟨(ht a.1 hp).1, (ht a.2 hq).1, (ht a.1 hp).2, hlt, hle⟩
  · rw [Nat.cast_one, inv_one] at hm
    linarith only [hn, hmass, hm]

private theorem den_prime_ratio {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) :
    ((p : ℚ) / q).den = q := by
  have he := Rat.den_div_eq_of_coprime (a := (p : ℤ)) (b := (q : ℤ))
    (by exact_mod_cast hq.pos)
    (by simpa only [Int.natAbs_natCast] using (Nat.coprime_primes hp hq).mpr h)
  simpa only [Int.cast_natCast, Int.ofNat_inj] using he

/-- Large prime swaps send every site of a finite nonzero list outside
any fixed finite set. The reduced denominator of the ratio is the only
quantity that needs to be bounded. -/
theorem exists_swap_bound (J E : Finset ℚ) (hJ : 0 ∉ J) :
    ∃ B : ℕ, ∀ p q : ℕ, p.Prime → q.Prime → B < p → B < q → p ≠ q →
      ∀ s ∈ J, (p : ℚ) / q * s ∉ E ∧ (q : ℚ) / p * s ∉ E := by
  let B := J.sup (fun s => E.sup (fun e => (e / s).den))
  have avoids (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hqB : B < q) (hpq : p ≠ q)
      (s : ℚ) (hs : s ∈ J) : (p : ℚ) / q * s ∉ E := by
    intro he
    have hs0 : s ≠ 0 := fun h => hJ (h ▸ hs)
    have hden : (((p : ℚ) / q * s) / s).den ≤ B :=
      (Finset.le_sup (f := fun e => (e / s).den) he).trans
        (Finset.le_sup (f := fun z => E.sup (fun e => (e / z).den)) hs)
    rw [mul_div_cancel_right₀ _ hs0, den_prime_ratio hp hq hpq] at hden
    exact hqB.not_ge hden
  exact ⟨B, fun p q hp hq hpB hqB hne s hs =>
    ⟨avoids p q hp hq hqB hne s hs, avoids q p hq hp hpB hne.symm s hs⟩⟩

end Chowla.Swap
end

-- Chowla.Swap.Deviation
/-! # Mean absolute errors of the two prime counts

The first count uses the initial segment of length bX. The second count uses
the longer initial segment of length 2bX and its own center. The reciprocal
mass of the first coordinates suffices for both error bounds.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Swap

variable (u : Cut) (b : ℕ)

/-- Mean absolute error of a count of distinct prime divisors. -/
theorem I_prime_deviation_le (a : Finset ℕ) (ha : ∀ p ∈ a, p.Prime) :
    I u b (fun _ n => |(∑ p ∈ a, if p ∣ n then (1 : ℝ) else 0) -
      (∑ p ∈ a, (p : ℝ)⁻¹)|) ≤ (b : ℝ) * √(∑ p ∈ a, (p : ℝ)⁻¹) := by
  rcases a.eq_empty_or_nonempty with h | h
  · subst a
    simp
  let μ := ∑ p ∈ a, (p : ℝ)⁻¹
  have hμ : 0 < μ := sum_pos (fun p hp => inv_pos.mpr (Nat.cast_pos.mpr (ha p hp).pos)) h
  let f : Obs := fun _ n => (∑ p ∈ a, if p ∣ n then (1 : ℝ) else 0) - μ
  have hf : Bdd f := (bdd_dvd_count a).sub (bdd_const μ)
  have hs := Real.sq_sqrt hμ.le
  have hpoint (X n : ℕ) : 2 * √μ * |f X n| ≤ (f X n)^2 + μ := by
    have hsq := sq_nonneg (√μ - |f X n|)
    rw [sub_sq, hs, sq_abs] at hsq
    linarith only [hsq]
  have hi := I_mono u b ((bdd_const (2 * √μ)).mul hf.abs) (hf.sq.add (bdd_const μ)) hpoint
  rw [I_const_mul u b _ hf.abs, I_add u b hf.sq (bdd_const μ), I_const] at hi
  have hv : I u b (fun X n => (f X n)^2) ≤ b * μ := I_prime_variance_le u b a ha
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0 : ℝ) < 2) (Real.sqrt_pos.mpr hμ))
  calc
    _ ≤ b * μ + b * μ := hi.trans (add_le_add_left hv _)
    _ = 2 * √μ * ((b : ℝ) * √μ) := by
      calc
        _ = 2 * (b : ℝ) * μ := by ring
        _ = 2 * (b : ℝ) * (√μ)^2 := by rw [hs]
        _ = _ := by ring

/-- Injective labels can be summed over their original index set. -/
theorem I_prime_deviation_indexed {α : Type*} (s : Finset α) (r : α → ℕ)
    (hr : Set.InjOn r (s : Set α)) (hp : ∀ i ∈ s, (r i).Prime) :
    I u b (fun _ n => |(∑ i ∈ s, if r i ∣ n then (1 : ℝ) else 0) -
      (∑ i ∈ s, (r i : ℝ)⁻¹)|) ≤ (b : ℝ) * √(∑ i ∈ s, (r i : ℝ)⁻¹) := by
  have hp' : ∀ p ∈ s.image r, p.Prime := by
    intro p h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    exact hp i hi
  simpa only [sum_image hr] using I_prime_deviation_le u b (s.image r) hp'

theorem pair_images_injective (s : Finset (ℕ × ℕ))
    (hd : ∀ a ∈ s, ∀ c ∈ s, a ≠ c → Disjoint ({a.1, a.2} : Finset ℕ) {c.1, c.2}) :
    Set.InjOn Prod.fst (s : Set (ℕ × ℕ)) ∧ Set.InjOn Prod.snd (s : Set (ℕ × ℕ)) := by
  constructor
  · intro a ha c hc he
    by_contra hne
    exact disjoint_left.mp (hd a ha c hc hne) (show a.1 ∈ ({a.1, a.2} : Finset ℕ) by simp)
      (by simp [he])
  · intro a ha c hc he
    by_contra hne
    exact disjoint_left.mp (hd a ha c hc hne) (show a.2 ∈ ({a.1, a.2} : Finset ℕ) by simp)
      (by simp [he])

/-- The reciprocal mass of the second coordinates is bounded by that of the first. -/
theorem pair_mass_le (s : Finset (ℕ × ℕ)) (hp : ∀ a ∈ s, 0 < a.1 ∧ a.1 ≤ a.2) :
    (∑ a ∈ s, (a.2 : ℝ)⁻¹) ≤ ∑ a ∈ s, (a.1 : ℝ)⁻¹ := by
  refine sum_le_sum fun a ha => ?_
  simpa only [one_div] using one_div_le_one_div_of_le
    (Nat.cast_pos.mpr (hp a ha).1 : (0 : ℝ) < a.1) (Nat.cast_le.mpr (hp a ha).2)

/-- Simultaneous deviation estimates for the two counts of a prime matching. -/
theorem pair_deviation_le {B : ℕ} (s : Finset (ℕ × ℕ))
    (hs : ∀ a ∈ s, Nat.Prime a.1 ∧ Nat.Prime a.2 ∧ B < a.1 ∧ a.1 < a.2 ∧ a.2 ≤ 2 * a.1)
    (hd : ∀ a ∈ s, ∀ c ∈ s, a ≠ c → Disjoint ({a.1, a.2} : Finset ℕ) {c.1, c.2}) :
    I u b (fun _ n => |(∑ a ∈ s, if a.1 ∣ n then (1 : ℝ) else 0) -
        (∑ a ∈ s, (a.1 : ℝ)⁻¹)|) ≤ (b : ℝ) * √(∑ a ∈ s, (a.1 : ℝ)⁻¹) ∧
    I u (2*b) (fun _ n => |(∑ a ∈ s, if a.2 ∣ n then (1 : ℝ) else 0) -
        (∑ a ∈ s, (a.2 : ℝ)⁻¹)|) ≤ 2 * (b : ℝ) * √(∑ a ∈ s, (a.1 : ℝ)⁻¹) := by
  obtain ⟨hfst, hsnd⟩ := pair_images_injective s hd
  have hm := pair_mass_le s (fun a ha => ⟨(hs a ha).1.pos, (hs a ha).2.2.2.1.le⟩)
  refine ⟨I_prime_deviation_indexed u b s Prod.fst hfst (fun a ha => (hs a ha).1), ?_⟩
  apply (I_prime_deviation_indexed u (2*b) s Prod.snd hsnd (fun a ha => (hs a ha).2.1)).trans
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) (by positivity)

/-- Disjoint comparable prime pairs of any prescribed reciprocal mass with both
absolute error bounds on the ordinary law. -/
theorem exists_prime_pairs_deviation (B : ℕ) (K : ℝ) :
    ∃ s : Finset (ℕ × ℕ),
      (∀ a ∈ s, Nat.Prime a.1 ∧ Nat.Prime a.2 ∧ B < a.1 ∧ a.1 < a.2 ∧ a.2 ≤ 2 * a.1) ∧
      (∀ a ∈ s, ∀ c ∈ s, a ≠ c → Disjoint ({a.1, a.2} : Finset ℕ) {c.1, c.2}) ∧
      K ≤ (∑ a ∈ s, (a.1 : ℝ)⁻¹) ∧
      I u b (fun _ n => |(∑ a ∈ s, if a.1 ∣ n then (1 : ℝ) else 0) -
        (∑ a ∈ s, (a.1 : ℝ)⁻¹)|) ≤ (b : ℝ) * √(∑ a ∈ s, (a.1 : ℝ)⁻¹) ∧
      I u (2*b) (fun _ n => |(∑ a ∈ s, if a.2 ∣ n then (1 : ℝ) else 0) -
        (∑ a ∈ s, (a.2 : ℝ)⁻¹)|) ≤ 2 * (b : ℝ) * √(∑ a ∈ s, (a.1 : ℝ)⁻¹) := by
  obtain ⟨s, hs, hd, hK⟩ := exists_prime_pairs B K
  exact ⟨s, hs, hd, hK, pair_deviation_le u b s hs hd⟩

end Chowla.Swap
end
end

-- Chowla.Swap.Transport
/-! # Positive observations under prime swaps

Changing p to q sends the positive initial segment of length bX to a subset
of the q-multiples in the initial segment of length 2bX. Summing first and
then using the second coordinate deviation controls the total cost
without any independence assumption on the observation.
-/

noncomputable section
noncomputable section
open Filter Finset Chowla.Law
namespace Chowla.Swap

variable (u : Cut) (b : ℕ) {f : Obs}

lemma bdd_guard_dvd (d : ℕ) (hf : Bdd f) :
    Bdd fun X n => if d ∣ n then f X n else 0 := by
  simpa only [ite_mul, one_mul, zero_mul] using (bdd_dvd d).mul hf

lemma bdd_swap (p q : ℕ) (hf : Bdd f) :
    Bdd fun X n => if p ∣ n then f X (q*(n/p)) else 0 :=
  bdd_guard_dvd p (hf.comp (fun n => q*(n/p)))

lemma sum_dvd_mul (N d : ℕ) (g : ℕ → ℝ) :
    (∑ i ∈ range N, if d ∣ i + 1 then g (i+1) else 0) =
      ∑ i ∈ range (N / d), g (d * (i + 1)) := by
  rw [← sum_dvd_div N d (fun n => g (d*n))]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : d ∣ i + 1
  · rw [ite_eq_left hi, ite_eq_left hi, Nat.mul_div_cancel' hi]
  · rw [ite_eq_right hi, ite_eq_right hi]

/-- Changing a divisor p into q at most twice as large, for a nonnegative
observation. This holds already on every finite grid. -/
theorem I_swap_le {p q : ℕ} (hf : Bdd f) (h0 : ∀ X n, 0 ≤ f X n)
    (hp : 0 < p) (hq : 0 < q) (hqp : q ≤ 2*p) :
    I u b (fun X n => if p ∣ n then f X (q*(n/p)) else 0) ≤
      I u (2*b) (fun X n => if q ∣ n then f X n else 0) := by
  apply le_of_tendsto_of_tendsto (tendsto_I u b (bdd_swap p q hf))
    (tendsto_I u (2*b) (bdd_guard_dvd q hf))
  refine Eventually.of_forall fun X => ?_
  have hlen : b * X / p ≤ 2 * b * X / q := by
    apply (Nat.le_div_iff_mul_le hq).mpr
    calc
      _ ≤ b * X / p * (2 * p) := Nat.mul_le_mul_left _ hqp
      _ = 2 * (b * X / p * p) := by ring
      _ ≤ 2 * (b * X) := Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le hp).mp le_rfl)
      _ = _ := by rw [Nat.mul_assoc]
  simp only [raw]
  rw [sum_dvd_div (b*X) p (fun n => f X (q*n)), sum_dvd_mul (2*b*X) q (f X)]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact sum_le_sum_of_subset_of_nonneg (range_mono hlen) (fun i _ _ => h0 X _)

/-- Aggregate transport bound with the reciprocal mass of the second
coordinates in the main term and that of the first in the error. -/
theorem I_swap_sum_le {B : ℕ} (s : Finset (ℕ × ℕ))
    (hs : ∀ a ∈ s, Nat.Prime a.1 ∧ Nat.Prime a.2 ∧ B < a.1 ∧ a.1 < a.2 ∧ a.2 ≤ 2 * a.1)
    (hd : ∀ a ∈ s, ∀ c ∈ s, a ≠ c → Disjoint ({a.1, a.2} : Finset ℕ) {c.1, c.2})
    {C : ℝ} (hf : ∀ X n, |f X n| ≤ C) (h0 : ∀ X n, 0 ≤ f X n) :
    I u b (fun X n => ∑ a ∈ s, if a.1 ∣ n then f X (a.2*(n/a.1)) else 0) ≤
      (∑ a ∈ s, (a.2 : ℝ)⁻¹) * I u (2*b) f +
      2 * (b : ℝ) * √(∑ a ∈ s, (a.1 : ℝ)⁻¹) * C := by
  let μ := ∑ a ∈ s, (a.2 : ℝ)⁻¹
  let w : Obs := fun _ n => ∑ a ∈ s, if a.2 ∣ n then (1 : ℝ) else 0
  have hw : Bdd w := bdd_sum s (fun a _ n => if a.2 ∣ n then (1 : ℝ) else 0)
    (fun a _ => bdd_dvd a.2)
  have hC : 0 ≤ C := (abs_nonneg _).trans (hf 0 0)
  have hb : Bdd f := ⟨C, hf⟩
  have herr := (hw.sub (bdd_const μ)).abs
  calc
    _ ≤ I u (2*b) (fun X n => ∑ a ∈ s, if a.2 ∣ n then f X n else 0) := by
      rw [I_sum u b s (fun a X n => if a.1 ∣ n then f X (a.2*(n/a.1)) else 0)
            (fun a _ => bdd_swap _ _ hb),
          I_sum u (2*b) s (fun a X n => if a.2 ∣ n then f X n else 0)
            (fun a _ => bdd_guard_dvd _ hb)]
      refine sum_le_sum fun a ha => ?_
      obtain ⟨hp, hq, _, _, hqp⟩ := hs a ha
      exact I_swap_le u b hb h0 hp.pos hq.pos hqp
    _ = I u (2*b) (fun X n => w X n * f X n) := by
      simp only [w, sum_mul, ite_mul, one_mul, zero_mul]
    _ ≤ I u (2*b) (fun X n => μ * f X n + |w X n - μ| * C) := by
      apply I_mono u _ (hw.mul hb) (((bdd_const μ).mul hb).add (herr.mul (bdd_const C)))
      intro X n
      have hk := mul_le_mul (le_abs_self (w X n - μ)) ((le_abs_self _).trans (hf X n))
        (h0 X n) (abs_nonneg _)
      rw [sub_mul] at hk
      exact sub_le_iff_le_add'.mp hk
    _ ≤ _ := by
      rw [I_add u _ ((bdd_const μ).mul hb) (herr.mul (bdd_const C)),
        I_const_mul u _ _ hb, I_mul_const u _ herr]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (pair_deviation_le u b s hs hd).2 hC)

end Chowla.Swap
end
end

-- Chowla.Law.Actions
/-! # Translations, divisibility slices and time restrictions of the ordinary law

Translation loses two bounded end sums. The other identities already hold
on each finite grid, including for observations without a uniform bound.
-/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
namespace Chowla.Law

private theorem raw_shift_error (b : ℕ) {f : Obs} (hf : Bdd f) (a : ℕ) :
    Tendsto (fun X => raw b (fun Y n => f Y (n+a)) X - raw b f X) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hf
  refine squeeze_zero_norm (fun X => ?_)
    (tendsto_const_div_atTop_nhds_zero_nat ((a : ℝ) * C + a * C))
  let F (i : ℕ) := f X (i+1)
  have bound (k : ℕ) : |∑ i ∈ range a, F (k+i)| ≤ (a : ℝ) * C := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa only [card_range, nsmul_eq_mul] using
      sum_le_card_nsmul (range a) (fun i => |F (k+i)|) C (fun i _ => hC X _)
  have h := sum_range_add F a (b*X)
  rw [Nat.add_comm a (b*X), sum_range_add F (b*X) a] at h
  have hshift : (∑ i ∈ range (b*X), f X (i+1+a)) = ∑ i ∈ range (b*X), F (a+i) :=
    sum_congr rfl fun i _ => congrArg (f X) (by omega : i+1+a = a+i+1)
  have hend : (∑ i ∈ range (b*X), F (a+i)) - (∑ i ∈ range (b*X), F i) =
      (∑ i ∈ range a, F (b*X+i)) - (∑ i ∈ range a, F (0+i)) := by
    simp only [zero_add]
    linarith only [h]
  rw [Real.norm_eq_abs, raw, raw, ← sub_div, hshift, hend, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right
    ((abs_sub _ _).trans (add_le_add (bound (b*X)) (bound 0))) (Nat.cast_nonneg _)

/-- Every fixed forward shift preserves the integral of a bounded observation. -/
theorem I_shift (u : Cut) (b : ℕ) {f : Obs} (hf : Bdd f) (a : ℕ) :
    I u b (fun X n => f X (n+a)) = I u b f := by
  apply sub_eq_zero.mp
  exact tendsto_nhds_unique
    ((tendsto_I u b (hf.comp (fun n => n+a))).sub (tendsto_I u b hf))
    ((raw_shift_error b hf a).mono_left u.large)

/-- Division by d identifies its divisibility slice with the shorter grid. -/
theorem I_slice (u : Cut) (b : ℕ) (f : Obs) {d : ℕ} (hd : 0 < d) :
    I u (d*b) (fun X n => if d ∣ n then f X (n/d) else 0) = I u b f := by
  have he : raw (d*b) (fun X n => if d ∣ n then f X (n/d) else 0) = raw b f := by
    funext X
    rw [raw, raw, Swap.sum_dvd_div, Nat.mul_assoc, Nat.mul_div_cancel_left _ hd]
  unfold I
  rw [he]

/-- Dilation pulls an observation back from a divisibility slice. -/
theorem I_dilate (u : Cut) (b : ℕ) (f : Obs) {d : ℕ} (hd : 0 < d) :
    I u (d*b) (fun X n => if d ∣ n then f X n else 0) =
      I u b (fun X n => f X (d*n)) := by
  rw [← I_slice u b (fun X n => f X (d*n)) hd]
  apply I_congr
  intro X n _ _
  by_cases hn : d ∣ n
  · rw [ite_eq_left hn, ite_eq_left hn, Nat.mul_div_cancel' hn]
  · rw [ite_eq_right hn, ite_eq_right hn]

/-- Restricting the time coordinate to (0,a] shortens the integral. -/
theorem I_restrict (u : Cut) {a b : ℕ} (hab : a ≤ b) (f : Obs) :
    I u b (fun X n => if n ≤ a*X then f X n else 0) = I u a f := by
  have he : raw b (fun X n => if n ≤ a*X then f X n else 0) = raw a f := by
    funext X
    have ht : (range (b*X)).filter (fun i => i+1 ≤ a*X) = range (a*X) := by
      ext i
      rw [mem_filter, mem_range, mem_range]
      have := Nat.mul_le_mul_right X hab
      omega
    rw [raw, raw, ← sum_filter, ht]
  unfold I
  rw [he]

end Chowla.Law
end
end

-- Chowla.Law.Residual
/-! # Testing the exterior residual -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
namespace Chowla.Law

variable {u : Cut} {a b : ℕ} {f g : Obs} {δ ε t : ℝ}

theorem Fit.resid_le (hf : Fit u b f δ) (hg : Exterior {0} g) (t : ℝ) :
    2*t*resid u b f g ≤ t^2 * I u b (fun X n => (g X n)^2) + δ := by
  have h := hf.near _ (hf.ext.add (hg.map fun x => t*x))
  rw [loss_variation u b hf.ext.bdd hg.bdd] at h
  linarith

theorem Fit.abs_resid_le (hf : Fit u b f δ) (hg : Exterior {0} g)
    {C : ℝ} (hC : ∀ X n, |g X n| ≤ C) (ht : 0 < t) :
    |resid u b f g| ≤ (t^2 * (b * C^2) + δ) / (2*t) := by
  have h := I_mono u b hg.bdd.sq (bdd_const (C^2)) (fun X n => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC X n) _)
  rw [I_const] at h
  have hm := mul_le_mul_of_nonneg_left h (sq_nonneg t)
  rw [le_div_iff₀ (by positivity : 0 < 2*t), mul_comm, ← abs_of_pos (by positivity : 0 < 2*t),
    ← abs_mul, abs_le]
  have hn := hf.resid_le hg (-t)
  rw [neg_sq] at hn
  constructor <;> linarith only [hn, hm, hf.resid_le hg t]

/-- The prediction at site a may be tested against any observation omitting a. -/
theorem Fit.test (hf : Fit u b f δ) (a : ℕ) (hg : Exterior {↑a} g)
    {C : ℝ} (hC : ∀ X n, |g X n| ≤ C) (ht : 0 < t) :
    |I u b (fun X n => (L (n+a) - f X (n+a)) * g X n)| ≤
    (t^2 * (b * C^2) + δ) / (2*t) := by
  let w : Obs := fun X n => if a ≤ n then g X (n-a) else 0
  have hw : Exterior {0} w := by simpa [w] using hg.shiftSub a
  have hwC : ∀ X n, |w X n| ≤ C := by
    intro X n
    dsimp [w]
    split
    · exact hC _ _
    rw [abs_zero]
    exact (abs_nonneg _).trans (hC X n)
  have h := hf.abs_resid_le hw hwC ht
  unfold resid at h
  rw [← I_shift _ _ ((bdd_L.sub hf.ext.bdd).mul hw.bdd) a] at h
  simpa [w] using h

theorem Fit.unit_test (hf : Fit u b f (t^2)) (a : ℕ) (hg : Exterior {↑a} g)
    (hC : UnitBound g) (ht : 0 < t) :
    |I u b (fun X n => (L (n+a) - f X (n+a)) * g X n)| ≤
    t * (b + 1) / 2 := by
  apply (hf.test a hg (C := 1) hC ht).trans
  exact le_of_eq (by field_simp)

end Chowla.Law
end
end

-- Chowla.Law.Products
/-! # Replacing a product of signs by a product of exterior predictions

At each step the factors still awaiting replacement are distinct from the
tested site. The already replaced factors omit it by the difference-set
condition. This lets us use a single residual test per factor.
-/

noncomputable section
open Finset
noncomputable section
namespace Chowla.Law

variable {u : Cut} {b : ℕ} {f g : Obs} {t : ℝ}

/-- Omitting all differences suffices for each shifted observation to omit
every tested site. -/
theorem Exterior.shift_of_differences {s : Finset ℕ}
    (hf : Exterior ((s ×ˢ s).image (fun p => (p.1 : ℚ) - p.2)) f) :
    ∀ a ∈ s, ∀ i ∈ s, Exterior {↑a} (fun X n => f X (n+i)) := by
  intro a ha i hi
  apply (hf.shift i).mono
  refine singleton_subset_iff.mpr (mem_image.mpr ⟨(a : ℚ) - i, ?_, sub_add_cancel _ _⟩)
  exact mem_image.mpr ⟨(a, i), mem_product.mpr ⟨ha, hi⟩, rfl⟩

theorem UnitBound.prod_shifts (hf : UnitBound f) (s : Finset ℕ) :
    UnitBound (fun X n => ∏ i ∈ s, f X (n+i)) := by
  intro X n
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => hf X _)

private theorem unit_mul (hf : UnitBound f) (hg : UnitBound g) :
    UnitBound (fun X n => f X n * g X n) := by
  intro X n
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hg X n)).trans (hf X n)

/-- The weight records earlier replacements and omits all sites still to be tested. -/
theorem Fit.weighted_products (hf : Fit u b f (t^2)) (ht : 0 < t) (s : Finset ℕ)
    (hE : ∀ a ∈ s, ∀ i ∈ s, Exterior {↑a} (fun X n => f X (n+i)))
    (hg : UnitBound g) (hG : ∀ a ∈ s, Exterior {↑a} g) :
    |I u b (fun X n => ((∏ a ∈ s, L (n+a)) - (∏ a ∈ s, f X (n+a))) * g X n)| ≤
      s.card * (t * (b + 1) / 2) := by
  induction s using Finset.induction_on generalizing g with
  | empty => simp
  | @insert a s ha ih =>
    let W : Obs := fun X n => (∏ i ∈ s, L (n+i)) * g X n
    let G : Obs := fun X n => f X (n+a) * g X n
    have hW : UnitBound W := unit_mul (unit_L.prod_shifts s) hg
    have hG' : UnitBound G := unit_mul (f := fun X n => f X (n+a)) (fun X _ => hf.bound X _) hg
    have hWE : Exterior {↑a} W := by
      apply Exterior.mul _ (hG a (mem_insert_self ..))
      refine Exterior.prod s (F := fun i _ n => L (n+i)) ?_
      intro i hi
      have hia : i ≠ a := by rintro rfl; exact ha hi
      exact Exterior.signNat i (by simp [hia])
    have hGE : ∀ i ∈ s, Exterior {↑i} G := fun i hi =>
      (hE i (mem_insert_of_mem hi) a (mem_insert_self ..)).mul (hG i (mem_insert_of_mem hi))
    have hsub := ih (fun i hi j hj => hE i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)) hG' hGE
    have h₁ := ((bdd_L.comp (· + a)).sub (hf.bound.bdd.comp (· + a))).mul hW.bdd
    have h₂ := ((unit_L.prod_shifts s).bdd.sub (hf.bound.prod_shifts s).bdd).mul hG'.bdd
    have he :
        (fun X n => ((∏ i ∈ insert a s, L (n+i)) - (∏ i ∈ insert a s, f X (n+i))) * g X n) =
        (fun X n => (L (n+a) - f X (n+a)) * W X n +
          ((∏ i ∈ s, L (n+i)) - (∏ i ∈ s, f X (n+i))) * G X n) := by
      funext X n
      simp only [prod_insert ha, W, G]
      ring
    rw [he, I_add u b h₁ h₂, card_insert_of_notMem ha, Nat.cast_succ, add_mul, one_mul, add_comm
      ((s.card : ℝ) * _)]
    exact (abs_add_le _ _).trans (add_le_add (hf.unit_test a hWE hW ht) hsub)

/-- The product replacement error is at most the sum of the single-site errors. -/
theorem Fit.products (hf : Fit u b f (t^2)) (ht : 0 < t) (s : Finset ℕ)
    (hE : ∀ a ∈ s, ∀ i ∈ s, Exterior {↑a} (fun X n => f X (n+i))) :
    |I u b (fun _ n => ∏ a ∈ s, L (n+a)) - I u b (fun X n => ∏ a ∈ s, f X (n+a))| ≤
      s.card * (t * (b + 1) / 2) := by
  rw [← I_sub u b (unit_L.prod_shifts s).bdd (hf.bound.prod_shifts s).bdd]
  simpa only [mul_one] using hf.weighted_products ht s hE (g := fun _ _ => 1)
    (fun _ _ => by simp) (fun _ _ => Exterior.const 1)

end Chowla.Law
end
end

-- Chowla.Law.Covariance
/-! # Covariance of near-optimal exterior predictions

A competitor on an initial segment or a divisibility slice can be used on the whole
interval by leaving the original predictor unchanged elsewhere. The change
in squared loss is therefore exactly the change on the smaller grid.
-/

noncomputable section
noncomputable section
namespace Chowla.Law

variable {u : Cut} {a d b B : ℕ} {f g : Obs} {δ : ℝ}

private theorem loss_sub_eq (u : Cut) (b : ℕ) (hf : Bdd f) (hg : Bdd g) :
    loss u b f - loss u b g =
      I u b (fun X n => (L n - f X n)^2 - (L n - g X n)^2) :=
  (I_sub u b (bdd_L.sub hf).sq (bdd_L.sub hg).sq).symm

/-- A shorter initial segment inherits the same absolute loss tolerance. -/
theorem Fit.restrict (hf : Fit u b f δ) (hab : a ≤ b) : Fit u a f δ := by
  refine ⟨hf.ext, hf.bound, ?_⟩
  intro g hg
  let k : Obs := fun X n => f X n + if n ≤ a*X then g X n - f X n else 0
  have hk : Exterior {0} k := hf.ext.add ((hg.sub hf.ext).restrict a)
  have e : loss u b f - loss u b k = loss u a f - loss u a g := by
    rw [loss_sub_eq u b hf.bound.bdd hk.bdd, loss_sub_eq u a hf.bound.bdd hg.bdd,
      ← I_restrict u hab]
    apply I_congr
    intro X n _ _
    by_cases hn : n ≤ a*X <;> simp [k, hn]
  linarith only [e, hf.near k hk]

private theorem sq_move_L (hd : 0 < d) (x y : ℝ) :
    (L d * x - y)^2 = (x - L d * y)^2 := by
  have h : L d * (L d * x - y) = x - L d * y := by
    rw [mul_sub, ← mul_assoc, ← sq, L_sq hd, one_mul]
  rw [← h, mul_pow, L_sq hd, one_mul]

/-- Pullback from multiples of d, corrected by the Liouville sign, is a fit. -/
theorem Fit.dilate (hf : Fit u (d*b) f δ) (hd : 0 < d) :
    Fit u b (fun X n => L d * f X (d*n)) δ := by
  let F : Obs := fun X n => L d * f X (d*n)
  have hF : Exterior {0} F := (Exterior.const (L d)).mul (hf.ext.dilate hd)
  refine ⟨hF, ?_, ?_⟩
  · intro X n
    rw [abs_mul, abs_L_eq hd, one_mul]
    exact hf.bound X _
  intro g hg
  let k : Obs := fun X n => f X n +
    ((if d ∣ n then L d * g X (n/d) else 0) - (if d ∣ n then f X n else 0))
  have hk : Exterior {0} k :=
    hf.ext.add ((((Exterior.const (L d)).mul hg).divide hd).sub (hf.ext.restrictDvd hd))
  let D : Obs := fun X n => (L n - f X n)^2 - (L n - k X n)^2
  have e : loss u (d*b) f - loss u (d*b) k = loss u b F - loss u b g := by
    rw [loss_sub_eq u (d*b) hf.bound.bdd hk.bdd, loss_sub_eq u b hF.bdd hg.bdd]
    calc
      I u (d*b) D = I u (d*b) (fun X n => if d ∣ n then D X n else 0) := by
        apply I_congr
        intro X n _ _
        by_cases hn : d ∣ n <;> simp [hn, D, k]
      _ = I u b (fun X n => D X (d*n)) := I_dilate u b D hd
      _ = _ := by
        apply I_congr
        intro X n _ _
        have hk' : k X (d*n) = L d * g X n := by
          simp [k, Nat.mul_div_cancel_left _ hd]
        dsimp only [D, F]
        rw [hk', L_mul, sq_move_L hd, ← mul_sub, mul_pow, L_sq hd, one_mul]
  change loss u b F ≤ loss u b g + δ
  linarith only [e, hf.near k hk]

/-- The discrepancy between a dilated fit and its signed value has squared
integral at most four times the loss tolerance throughout the common initial segment. -/
theorem Fit.covariance (hf : Fit u B f δ) (hd : 0 < d) (hdb : d*b ≤ B) :
    sqerr u b (fun X n => f X (d*n)) (fun X n => L d * f X n) ≤ 4*δ := by
  have hb : b ≤ B := (Nat.le_mul_of_pos_left b hd).trans hdb
  calc
    _ = sqerr u b (fun X n => L d * f X (d*n)) f :=
      I_congr u b fun X n _ _ => (sq_move_L hd (f X (d*n)) (f X n)).symm
    _ ≤ 2 * (δ + δ) := ((hf.restrict hdb).dilate hd).sqerr_le (hf.restrict hb)
    _ = 4 * δ := by linarith

end Chowla.Law
end
end

-- Chowla.Law.Swap
/-! # Replacing a prime divisor of the sampled integer -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
namespace Chowla.Law

open Chowla.Swap
variable {u : Cut} {a b B p q : ℕ} {f g : Obs} {δ ε : ℝ}

theorem I_prefix (u : Cut) (hab : a ≤ b) (hf : Bdd f) (h0 : ∀ X n, 0 ≤ f X n) :
    I u a f ≤ I u b f := by
  rw [← I_restrict u hab]
  have hh : Bdd (fun X n => if n ≤ a*X then f X n else 0) := by
    obtain ⟨C, hC⟩ := hf
    refine ⟨C, fun X n => ?_⟩
    dsimp only
    split
    · exact hC _ _
    rw [abs_zero]
    exact (abs_nonneg _).trans (hC X n)
  apply I_mono _ _ hh hf
  intro X n
  split
  · exact le_rfl
  exact h0 _ _

theorem L_prime {p : ℕ} (hp : p.Prime) : L p = -1 := by
  simp [L, ArithmeticFunction.liouville_apply hp.ne_zero, ArithmeticFunction.cardFactors_apply_prime hp]

theorem Fit.dist_le (hf : Fit u b f δ) (hg : Fit u b g δ) (he : 0 ≤ ε)
    (hδ : 4 * b * δ ≤ ε^2) :
    I u b (fun X n => |f X n - g X n|) ≤ ε := by
  have h := I_dist_sq_le u b hf.bound.bdd hg.bound.bdd
  have hm := mul_le_mul_of_nonneg_left (hf.sqerr_le hg) (Nat.cast_nonneg b : (0:ℝ) ≤ b)
  exact le_of_sq_le_sq (by linarith only [h, hm, hδ]) he

theorem Fit.weaken (hf : Fit u b f δ) (hd : δ ≤ ε) : Fit u b f ε :=
  ⟨hf.ext, hf.bound, fun k hk => (hf.near k hk).trans (by linarith)⟩

def swapDiff (f : Obs) (p q : ℕ) : Obs :=
  fun X n => if p ∣ n then |f X n - f X (q*(n/p))| else 0

theorem Bdd.swapDiff (hf : Bdd f) (p q : ℕ) : Bdd (Law.swapDiff f p q) :=
  bdd_guard_dvd p (hf.sub (hf.comp (fun n => q*(n/p)))).abs

theorem Fit.swapDiff_le (hf : Fit u B f δ) (hp : p.Prime) (hq : q.Prime)
    (hpb : p*b ≤ B) (hqb : q*b ≤ B) (he : 0 ≤ ε) (hδ : 4*b*δ ≤ ε^2) :
    I u b (swapDiff f p q) ≤ ε := by
  have h := ((hf.restrict hpb).dilate hp.pos).dist_le
    ((hf.restrict hqb).dilate hq.pos) he hδ
  have ha : b ≤ p*b := Nat.le_mul_of_pos_left b hp.pos
  refine (I_prefix u ha (hf.bound.bdd.swapDiff p q) fun X n => ?_).trans ?_
  · simp only [swapDiff]
    split
    · exact abs_nonneg _
    exact le_rfl
  unfold swapDiff
  rw [I_dilate u b (fun X n => |f X n - f X (q*(n/p))|) hp.pos]
  simp only [L_prime hp, L_prime hq, neg_one_mul, neg_sub_neg] at h
  simpa only [Nat.mul_div_cancel_left _ hp.pos, abs_sub_comm] using h

/-- The predictor obtained by moving each available divisor to its match. -/
def substitute (s : Finset (ℕ × ℕ)) (f : Obs) : Obs :=
  fun X n => ∑ a ∈ s, if a.1 ∣ n then f X (a.2*(n/a.1)) else 0

theorem Bdd.substitute (hf : Bdd f) (s : Finset (ℕ × ℕ)) :
    Bdd (Law.substitute s f) :=
  bdd_sum s (fun a X n => if a.1 ∣ n then f X (a.2*(n/a.1)) else 0)
      fun _ _ => bdd_swap _ _ hf

theorem substitute_avoids {J E : Finset ℚ} (hf : Reads J f) (s : Finset (ℕ × ℕ))
    (h : ∀ a ∈ s, 0 < a.1 ∧ 0 < a.2 ∧ ∀ r ∈ J, (a.1:ℚ)/a.2*r ∉ E) :
    Exterior E (substitute s f) := by
  apply Exterior.sum s (F := fun a X n => if a.1 ∣ n then f X (a.2*(n/a.1)) else 0)
  intro a ha
  obtain ⟨hp,hq,hav⟩ := h a ha
  apply (hf.swap hp hq).exterior
  rw [disjoint_left]
  intro x hx hk
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
  exact hav _ hr hk

def firstCount (s : Finset (ℕ × ℕ)) : Obs :=
  fun _ n => ∑ a ∈ s, if a.1 ∣ n then (1:ℝ) else 0

theorem bdd_firstCount (s : Finset (ℕ × ℕ)) : Bdd (firstCount s) :=
  bdd_sum s (fun a _ n => if a.1 ∣ n then (1:ℝ) else 0) (fun a _ => bdd_dvd a.1)

theorem substitute_point (s : Finset (ℕ × ℕ)) (f : Obs) (hg : UnitBound g)
    (μ : ℝ) (X n : ℕ) :
    |μ * g X n - substitute s f X n| ≤ |firstCount s X n - μ| +
      (∑ a ∈ s, swapDiff g a.1 a.2 X n) +
        substitute s (fun X n => |g X n - f X n|) X n := by
  have h₁ : |μ * g X n - firstCount s X n * g X n| ≤ |firstCount s X n - μ| := by
    rw [← sub_mul, abs_mul, abs_sub_comm μ]
    exact mul_le_of_le_one_right (abs_nonneg _) (hg X n)
  apply (abs_sub_le _ (firstCount s X n * g X n) _).trans
  rw [add_assoc]
  apply add_le_add h₁
  simp only [firstCount, sum_mul, substitute, ← sum_sub_distrib, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => ?_)
  by_cases h : a.1 ∣ n
  · simp only [swapDiff, ite_eq_left h, one_mul]
    exact abs_sub_le _ _ _
  simp [swapDiff, h]

/-- No bound on the complexity of the predictor g is needed. -/
theorem I_substitute {A : ℕ} (s : Finset (ℕ × ℕ))
    (hs : ∀ a ∈ s, Nat.Prime a.1 ∧ Nat.Prime a.2 ∧ A < a.1 ∧ a.1 < a.2 ∧ a.2 ≤ 2*a.1)
    (hd : ∀ a ∈ s, ∀ c ∈ s, a ≠ c → Disjoint ({a.1, a.2} : Finset ℕ) {c.1, c.2})
    (hf : UnitBound f) (hg : Fit u B g δ) (hb : ∀ a ∈ s, a.2*b ≤ B)
    (he : 0 ≤ ε) (hδ : 4*b*δ ≤ ε^2) :
    let μ := ∑ a ∈ s, (a.1:ℝ)⁻¹
    I u b (fun X n => |μ * g X n - substitute s f X n|) ≤
      μ * I u (2*b) (fun X n => |g X n - f X n|) + 5*b*√μ + s.card*ε := by
  intro μ
  have h₁ := ((bdd_firstCount s).sub (bdd_const μ)).abs
  have h₂ := bdd_sum s (fun a => swapDiff g a.1 a.2) fun a _ =>
    hg.bound.bdd.swapDiff a.1 a.2
  have h₃ := (hg.bound.bdd.sub hf.bdd).abs.substitute s
  have h := I_mono u b (((bdd_const μ).mul hg.bound.bdd).sub (hf.bdd.substitute s)).abs
    ((h₁.add h₂).add h₃) (substitute_point s f hg.bound μ)
  rw [I_add _ _ (h₁.add h₂) h₃, I_add _ _ h₁ h₂,
    I_sum _ _ s (fun a => swapDiff g a.1 a.2) (fun a _ => hg.bound.bdd.swapDiff a.1 a.2)] at h
  have ha : I u b (fun X n => |firstCount s X n - μ|) ≤ b*√μ :=
    (pair_deviation_le u b s hs hd).1
  have hsum : (∑ a ∈ s, I u b (swapDiff g a.1 a.2)) ≤ s.card * ε := by
    rw [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro a hai
    obtain ⟨hp,hq,_,hpq,_⟩ := hs a hai
    exact hg.swapDiff_le hp hq
      ((Nat.mul_le_mul_right b hpq.le).trans (hb _ hai)) (hb _ hai) he hδ
  have hlen : ∀ X n, |(|g X n - f X n|)| ≤ 2 := by
    intro X n
    rw [abs_abs]
    exact (abs_sub _ _).trans (by linarith only [hf X n, hg.bound X n])
  have mass : (∑ a ∈ s, (a.2:ℝ)⁻¹) ≤ μ :=
    pair_mass_le s fun a hai => ⟨(hs a hai).1.pos, (hs a hai).2.2.2.1.le⟩
  have hnn := I_nonneg u (2*b) (hg.bound.bdd.sub hf.bdd).abs fun _ _ => abs_nonneg _
  have htr : I u b (substitute s (fun X n => |g X n - f X n|)) ≤
      μ * I u (2*b) (fun X n => |g X n - f X n|) + 2*b*√μ*2 :=
    (I_swap_sum_le (f := fun X n => |g X n - f X n|) u b s hs hd hlen fun _ _ => abs_nonneg _).trans
      (add_le_add (mul_le_mul_of_nonneg_right mass hnn) le_rfl)
  linarith only [h, ha, hsum, htr]

end Chowla.Law
end
end

-- Chowla.Law.Omit
/-! # Omitting finitely many sites from a near-optimal prediction -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
namespace Chowla.Law

open Chowla.Swap

variable {u : Cut} {b : ℕ} {f g : Obs} {δ ε η : ℝ}

/-- Squared error is Lipschitz on the cube. -/
theorem loss_le_dist (u : Cut) (b : ℕ) (hf : UnitBound f) (hg : UnitBound g) :
    loss u b f ≤ loss u b g + 4 * I u b (fun X n => |g X n - f X n|) := by
  rw [← I_const_mul _ _ _ (hg.bdd.sub hf.bdd).abs]
  unfold loss sqerr
  have h := (bdd_const 4).mul (hg.bdd.sub hf.bdd).abs
  rw [← I_add _ _ (bdd_L.sub hg.bdd).sq h]
  apply I_mono _ _ (bdd_L.sub hf.bdd).sq ((bdd_L.sub hg.bdd).sq.add h)
  intro X n
  have t : |2 * L n - f X n - g X n| ≤ 4 := by
    obtain ⟨x,y⟩ := abs_le.mp (abs_L n)
    obtain ⟨a,c⟩ := abs_le.mp (hf X n)
    obtain ⟨p,q⟩ := abs_le.mp (hg X n)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have e := mul_le_mul_of_nonneg_right t (abs_nonneg (g X n - f X n))
  rw [← abs_mul] at e
  linarith only [(le_abs_self _).trans e]

theorem clip_scaled_le (u : Cut) (b : ℕ) {μ : ℝ} (hμ : 0 < μ)
    (hg : UnitBound g) (hf : Bdd f)
    (h : I u b (fun X n => |μ*g X n - f X n|) ≤ μ * η) :
    I u b (fun X n => |g X n - clip (f X n / μ)|) ≤ η := by
  apply le_of_mul_le_mul_left _ hμ
  have h₀ := (hg.bdd.sub (unit_clip (fun X n => f X n / μ)).bdd).abs
  rw [← I_const_mul _ _ _ h₀]
  refine (I_mono u b ((bdd_const μ).mul h₀) (((bdd_const μ).mul hg.bdd).sub hf).abs ?_).trans h
  intro X n
  apply (mul_le_mul_of_nonneg_left (clip_dist (hg X n) _) hμ.le).trans
  rw [← abs_of_pos hμ, ← abs_mul, abs_of_pos hμ, mul_sub, mul_div_cancel₀ _ hμ.ne']

/-- A near-best fit can be chosen after any prescribed finite list of
signs has been hidden. Use one fixed fit first. The second fit can be
taken arbitrarily accurate once all prime pairs have been selected. -/
theorem exists_fit_away (u : Cut) (b : ℕ) (E : Finset ℚ) (hε : 0 < ε) :
    ∃ f : Obs, Fit u b f ε ∧ Exterior E f := by
  let η := ε/16
  have hη : 0 < η := by unfold η; positivity
  let δ := min η (η^2 / (4 * ((↑(2*b:ℕ):ℝ) + 1)))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨f, hf⟩ := exists_fit u (2*b) hδ
  obtain ⟨J,hJ,hfJ⟩ := hf.ext
  have hJ' : 0 ∉ J := by simpa using hJ
  obtain ⟨A,hA⟩ := exists_swap_bound J (insert 0 E) hJ'
  obtain ⟨s,hs,hd,hK⟩ := exists_prime_pairs A ((1 + 5*b / η)^2)
  let μ := ∑ a ∈ s, (a.1 : ℝ)⁻¹
  have hμ : 0 < μ := lt_of_lt_of_le (by positivity) hK
  have hm : 5*b*√μ ≤ μ*η := by
    have h1 : 1 + 5*b / η ≤ √μ := le_of_sq_le_sq (by rw [Real.sq_sqrt hμ.le]; exact hK)
      (Real.sqrt_nonneg _)
    have h2 := (div_le_iff₀ hη).mp (show 5*b / η ≤ √μ by linarith)
    apply (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg μ)).trans
    rw [mul_right_comm, ← sq, Real.sq_sqrt hμ.le]
  let τ := μ*η / ((s.card:ℝ) + 1)
  have hτ : 0 < τ := by unfold τ; positivity
  have hsτ : s.card * τ ≤ μ * η := by
    have ht : τ * ((s.card:ℝ)+1) = μ*η := div_mul_cancel₀ _ (by positivity)
    linarith only [hτ, ht]
  let ξ := min δ (τ^2 / (4*((b:ℝ)+1)))
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hξδ : ξ ≤ δ := min_le_left _ _
  have hδ' : 4*(↑(2*b:ℕ):ℝ)*δ ≤ η^2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4*((↑(2*b:ℕ):ℝ)+1))).mp
      (show δ ≤ _ from min_le_right _ (η^2 / (4*((↑(2*b:ℕ):ℝ)+1))))
    linarith only [h,hδ]
  have hξ' : 4*b*ξ ≤ τ^2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4*((b:ℝ)+1))).mp
      (show ξ ≤ _ from min_le_right _ (τ^2 / (4*((b:ℝ)+1))))
    linarith only [h,hξ]
  let B := 2*b + s.sup (fun a => a.2*b)
  have hb : 2*b ≤ B := Nat.le_add_right _ _
  have hb' : b ≤ B := by omega
  have hB : ∀ a ∈ s, a.2*b ≤ B := fun a ha =>
    (le_sup (f := fun a => a.2*b) ha).trans (Nat.le_add_left _ _)
  obtain ⟨g,hg⟩ := exists_fit u B hξ
  have hc := ((hg.restrict hb).weaken hξδ).dist_le hf hη.le hδ'
  have he := I_substitute s hs hd hf.bound hg hB hτ.le hξ'
  have hclose : I u b (fun X n => |μ*g X n - substitute s f X n|) ≤ μ * (3*η) := by
    have := mul_le_mul_of_nonneg_left hc hμ.le
    change _ ≤ μ * _ + 5*b*√μ + s.card*τ at he
    linarith only [this, he, hsτ, hm]
  have ho : Exterior (insert 0 E) (substitute s f) := by
    apply substitute_avoids hfJ s
    intro a ha
    obtain ⟨hp,hq,hpA,hpq,_⟩ := hs a ha
    exact ⟨hp.pos,hq.pos,fun r hr => (hA _ _ hp hq hpA (hpA.trans hpq) hpq.ne r hr).1⟩
  let w : Obs := fun X n => clip (substitute s f X n / μ)
  have hw : UnitBound w := unit_clip _
  have hw' : Exterior (insert 0 E) w := ho.map (fun x => clip (x/μ))
  refine ⟨w, ⟨hw'.mono (by simp), hw, ?_⟩, hw'.mono (subset_insert ..)⟩
  intro k hk
  have d : I u b (fun X n => |g X n - w X n|) ≤ 3*η :=
    clip_scaled_le u b hμ hg.bound (hf.bound.bdd.substitute s) hclose
  have loss_g := (hg.restrict hb').near k hk
  have bound := loss_le_dist u b hw hg.bound
  have hδη : δ ≤ η := min_le_left _ _
  have heη : 16*η = ε := by dsimp [η]; ring
  linarith only [hξδ,hδη,loss_g,bound,d,heη,hη]

end Chowla.Law
end
end
