import Mathlib
import Conjectures.Erdos.P509.Part1
/-
Erdős 509, ported to Goldbach (toolchain v4.36.0, Mathlib fc4f59e5).
Source: lefttosolve2/open-math-agents pull request 298833, author ksepehr,
file proofs/Erdos509.erdos_509.lean at commit 20df56514ddfece41847a827cc3bfc15aedffc86.
https://github.com/lefttosolve2/open-math-agents/pull/298833
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Changes: the statement of Erdos509.BoundedDiscCover is inlined as ECover.Goal,
the file is split into modules, and the final theorem is named for the task.
-/
section

/- Uniform bounds for families in the minimization argument. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

variable {K L F : Set ℂ} {μ ν ω : Measure ℂ} {U V W : ℂ → ℝ} {M N R : ℝ}

set_option maxHeartbeats 2000000 in
theorem Regular.ge_away (h : Regular μ U) (x : ℂ) (hr : ∀ᵐ w ∂μ, exp R ≤ ‖x-w‖) :
    R ≤ U x := by
  let := h.prob
  apply ge_of_tendsto (h.lim.tendsto_at x)
  filter_upwards [self_mem_nhdsWithin] with r hr'
  have he : ∀ᵐ w ∂μ, R ≤ cut r (x-w) := by
    filter_upwards [hr] with w hw
    simpa only [cut, log_exp] using log_le_log (exp_pos R)
      (hw.trans (le_max_right r _))
  have ht := integral_mono_ae (integrable_const R) (int_cut h.bounded hr' x) he
  simpa [pot] using ht

set_option maxHeartbeats 2000000 in
theorem Cert.average (c : Cert K μ U M) (d : Cert F ω W N)
    (hs : K ⊆ F) : (∫ z, U z ∂ω) = N := by
  let := c.prob
  rw [c.toRegular.mutual d.toRegular]
  exact integral_eq_const (c.onK.mono fun z hz => d.eq z (hs hz))

set_option maxHeartbeats 2000000 in
theorem Cert.center_lower (c : Cert K μ U M) (hk : IsCompact K) (hz : (0 : ℂ) ∈ K) :
    (cen μ).re ≤ diam K := by
  let := c.prob
  have hl : ∀ᵐ z ∂μ, ‖z‖ ≤ diam K := by
    filter_upwards [c.onK] with z h
    simpa using dist_le_diam_of_mem hk.isBounded h hz
  exact (Complex.re_le_norm _).trans (by simpa [cen] using
    (norm_integral_le_of_norm_le_const (f := fun z : ℂ => z) hl))

set_option maxHeartbeats 2000000 in
theorem diam_bound (ex : Existence) (h : Piece K) : diam K ≤ 4 * cap K := by
  apply diam_le_of_forall_dist_le_of_nonempty h.2.1.nonempty
  intro x hx y hy
  rw [dist_eq_norm]
  exact piece_dist_bound ex h hx hy

set_option maxHeartbeats 2000000 in
theorem no_far_parts (c : Cert K μ U M) (d : Cert L ν V N)
    {Q C D : ℝ} (e : Cert F ω W Q) (hs : K ⊆ F) (ht : L ⊆ F)
    (hc : Q ≤ C) (hm : D ≤ M) (hn : D ≤ N) :
    ∃ x ∈ K, ∃ y ∈ L, dist x y ≤ 2 * exp (2*C+1-D) := by
  let := e.prob
  by_contra! hfar
  let R := 2*C+1-D
  have lower (z : ℂ) : 2*C+1 ≤ U z + V z := by
    by_cases h : ∀ x ∈ K, exp R ≤ ‖z-x‖
    · have hu := c.toRegular.ge_away z (c.onK.mono h)
      unfold R at hu
      linarith [d.low z]
    · push Not at h
      obtain ⟨x,hx,hxz⟩ := h
      have hzy : ∀ y ∈ L, exp R ≤ ‖z-y‖ := by
        intro y hy
        have hf : 2 * exp R < dist x y := hfar x hx y hy
        have ht := dist_triangle x z y
        rw [dist_comm x z,dist_eq_norm z x,dist_eq_norm z y] at ht
        linarith
      have hv := d.toRegular.ge_away z (d.onK.mono hzy)
      unfold R at hv
      linarith [c.low z]
  have hi := c.toRegular.integrable e.toRegular
  have hj := d.toRegular.integrable e.toRegular
  have h := integral_mono (integrable_const (2*C+1)) (hi.add hj) lower
  rw [integral_add' hi hj,c.average e hs,d.average e ht] at h
  have h' : 2*C+1 ≤ Q+Q := by simpa using h
  linarith

def extent (C D : ℝ) := 8 * exp C + 2 * exp (2*C+1-D)

set_option maxHeartbeats 2000000 in
theorem parts_bounded (ex : Existence) {C D : ℝ} (e : Cert F ω W (level F))
    (hk : Piece K) (hl : Piece L) (hs : K ⊆ F) (ht : L ⊆ F)
    (hc : level F ≤ C) (hm : D ≤ level K) (hn : D ≤ level L)
    {z w : ℂ} (hz : z ∈ K) (hw : w ∈ L) :
    dist z w ≤ extent C D := by
  obtain ⟨μ,U,c⟩ := hk.family.cert ex
  obtain ⟨ν,V,d⟩ := hl.family.cert ex
  obtain ⟨x,hx,y,hy,hxy⟩ := no_far_parts c d e hs ht hc hm hn
  have h₁ := piece_dist_bound ex hk hz hx
  have h₂ := piece_dist_bound ex hl hy hw
  rw [← dist_eq_norm] at h₁ h₂
  have hc₁ : cap K ≤ exp C := exp_le_exp.mpr ((level_le c e hs).trans hc)
  have hc₂ : cap L ≤ exp C := exp_le_exp.mpr ((level_le d e ht).trans hc)
  unfold extent
  linarith [dist_triangle z x y, dist_triangle z y w]

end ECover
end

end

section

/- Hausdorff limits of finite families of compact nontrivial continua. -/
open MeasureTheory Set Filter Topology TopologicalSpace Metric Real
noncomputable section
namespace ECover

abbrev Tile := TopologicalSpace.NonemptyCompacts ℂ

variable {K : Tile} {A : ℕ → Tile}

set_option maxHeartbeats 2000000 in
theorem connected_limit (ht : Tendsto A atTop (𝓝 K))
    (ha : ∀ n, IsConnected (A n : Set ℂ)) : IsConnected (K : Set ℂ) := by
  refine ⟨K.nonempty,(isPreconnected_iff_subset_of_fully_disjoint_closed
    K.isCompact.isClosed).mpr ?_⟩
  intro u v hu hv hc hd
  obtain ⟨U,V,hU,hV,huU,hvV,hUV⟩ := normal_separation hu hv hd
  by_contra hn
  rw [not_or] at hn
  obtain ⟨x,hx,hxu⟩ := not_subset.mp hn.1
  obtain ⟨y,hy,hyv⟩ := not_subset.mp hn.2
  have hs : (K : Set ℂ) ⊆ U ∪ V := hc.trans (union_subset_union huU hvV)
  have h1 : ((K : Set ℂ) ∩ U).Nonempty := ⟨y,hy,huU ((hc hy).resolve_right hyv)⟩
  have h2 : ((K : Set ℂ) ∩ V).Nonempty := ⟨x,hx,hvV ((hc hx).resolve_left hxu)⟩
  have h3 : ∀ᶠ n in atTop, (A n : Set ℂ) ⊆ U ∪ V :=
    ht (TopologicalSpace.NonemptyCompacts.isOpen_subsets_of_isOpen
      (hU.union hV) |>.mem_nhds (x:=K) hs)
  have h4 : ∀ᶠ n in atTop, ((A n : Set ℂ) ∩ U).Nonempty :=
    ht (TopologicalSpace.NonemptyCompacts.isOpen_inter_nonempty_of_isOpen
      hU |>.mem_nhds (x:=K) h1)
  have h5 : ∀ᶠ n in atTop, ((A n : Set ℂ) ∩ V).Nonempty :=
    ht (TopologicalSpace.NonemptyCompacts.isOpen_inter_nonempty_of_isOpen
      hV |>.mem_nhds (x:=K) h2)
  obtain ⟨n,hn1,hn2,hn3⟩ := (h3.and (h4.and h5)).exists
  obtain ⟨z,_,hz,hz'⟩ := (ha n).isPreconnected U V hU hV hn1 hn2 hn3
  exact disjoint_left.mp hUV hz hz'

set_option maxHeartbeats 2000000 in
theorem diam_limit (ht : Tendsto A atTop (𝓝 K)) {a : ℝ} (ha : 0 < a)
    (hd : ∀ n, a ≤ diam (A n : Set ℂ)) :
    a/2 ≤ diam (K : Set ℂ) := by
  have hp : Tendsto (fun n => A n ×ˢ A n) atTop (𝓝 (K ×ˢ K)) :=
    TopologicalSpace.NonemptyCompacts.continuous_prod.continuousAt.tendsto.comp
      (ht.prodMk_nhds ht)
  let F := {p : ℂ × ℂ | a / 2 ≤ dist p.1 p.2}
  have hf : IsClosed F := isClosed_le continuous_const (continuous_fst.dist continuous_snd)
  have hh : ∀ᶠ n in atTop, (((A n ×ˢ A n : TopologicalSpace.NonemptyCompacts
      (ℂ × ℂ)) : Set (ℂ × ℂ)) ∩ F).Nonempty := by
    apply Eventually.of_forall
    intro n
    by_contra h
    have hle : diam (A n : Set ℂ) ≤ a/2 := by
      apply diam_le_of_forall_dist_le (half_pos ha).le
      intro x hx y hy
      exact le_of_not_ge fun hxy => h ⟨(x,y),⟨hx,hy⟩,hxy⟩
    linarith [hd n]
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,hxy⟩ :=
    (TopologicalSpace.NonemptyCompacts.isClosed_inter_nonempty_of_isClosed hf).mem_of_tendsto hp hh
  exact (show a/2 ≤ dist x y from hxy).trans (dist_le_diam_of_mem K.isCompact.isBounded hx hy)

def tilesUnion {ι : Type} [Finite ι] [Nonempty ι] (S : ι → Tile) : Tile :=
  ⟨⟨⋃ i, (S i : Set ℂ),isCompact_iUnion fun i => (S i).isCompact⟩,
   (S (Classical.arbitrary ι)).nonempty.mono (subset_iUnion _ _)⟩

set_option maxHeartbeats 2000000 in
theorem union_limit {ι : Type} [Finite ι] [Nonempty ι] {B : ℕ → ι → Tile} {L : ι → Tile}
    (ht : ∀ i, Tendsto (fun n => B n i) atTop (𝓝 (L i))) :
    Tendsto (fun n => tilesUnion (B n)) atTop (𝓝 (tilesUnion L)) := by
  apply EMetric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,hde⟩ := exists_between he
  have hc : ∀ᶠ n in atTop, ∀ i, edist (B n i) (L i) < δ :=
    eventually_all.mpr fun i => EMetric.tendsto_nhds.mp (ht i) δ hδ
  filter_upwards [hc] with n hn
  exact lt_of_le_of_lt (le_trans (hausdorffEDist_iUnion_le
    (s:=fun i => (B n i : Set ℂ)) (t:=fun i => (L i : Set ℂ)))
    (iSup_le fun i => (hn i).le)) hde

end ECover
end

end

section

/- Constraints on competitors, with a fixed point and one coordinate of the centroid. -/
open MeasureTheory Set Filter Topology TopologicalSpace Metric Real
noncomputable section
namespace ECover

def Stability : Prop :=
  ∀ (S : ℕ → Set ℂ) (K : Set ℂ) (μ : ℕ → Measure ℂ) (U : ℕ → ℂ → ℝ) (M : ℕ → ℝ)
    (ν : Measure ℂ) (V : ℂ → ℝ) (N a R : ℝ),
    (∀ n, IsCompact (S n)) → (∀ n, (S n).Nonempty) → IsCompact K → K.Nonempty →
    0 < a → (∀ n, Thick (S n) a) → Thick K a →
    (∀ n, S n ⊆ closedBall 0 R) → K ⊆ closedBall 0 R →
    Tendsto (fun n => hausdorffDist (S n) K) atTop (𝓝 0) →
    (∀ n, Cert (S n) (μ n) (U n) (M n)) → Cert K ν V N →
    Tendsto M atTop (𝓝 N) ∧ Tendsto (fun n => cen (μ n)) atTop (𝓝 (cen ν))

variable {ι : Type}

structure Feasible (A : ι → Set ℂ) (d : ℝ) (B : ι → Set ℂ) : Prop where
  pieces : ∀ i, Piece (B i)
  zero : (0 : ℂ) ∈ ⋃ i, B i
  upper : level (⋃ i, B i) ≤ level (⋃ i, A i)
  lower : ∀ S, Proper S → level (Block A S) ≤ level (Block B S)
  center : ∃ μ U, Cert (⋃ i, B i) μ U (level (⋃ i, B i)) ∧ d ≤ (cen μ).re

set_option maxHeartbeats 2000000 in
theorem block_single (A : ι → Set ℂ) (i : ι) : Block A {i} = A i := by
  ext z
  simp [Block]

set_option maxHeartbeats 2000000 in
theorem block_full (A : ι → Set ℂ) : Block A univ = ⋃ i, A i := by
  ext z
  simp [Block]

set_option maxHeartbeats 2000000 in
theorem union_single_of_subsingleton [Subsingleton ι] (A : ι → Set ℂ) (i : ι) :
    (⋃ j, A j) = A i := by
  exact Subset.antisymm (iUnion_subset fun j => (Subsingleton.elim j i) ▸ subset_rfl)
    (subset_iUnion A i)

variable {A B : ι → Set ℂ} {d D : ℝ}

set_option maxHeartbeats 2000000 in
theorem feasible_lower [Finite ι] [Nonempty ι] (ex : Existence) (hd : 0 < d) (A : ι → Set ℂ) :
    ∃ D : ℝ, ∀ B, Feasible A d B → ∀ i, D ≤ level (B i) := by
  obtain ⟨i₀,hi⟩ := Finite.exists_min fun i => level (A i)
  refine ⟨min (level (A i₀)) (log (d/4)),?_⟩
  intro B h i
  rcases subsingleton_or_nontrivial ι with hsub|hnt
  · obtain ⟨μ,U,c,hr⟩ := h.center
    have hle := c.center_lower (family_union h.pieces).compact h.zero
    rw [union_single_of_subsingleton B i] at hle
    have h' := diam_bound ex (h.pieces i)
    refine (min_le_right _ _).trans ((log_le_iff_le_exp (by positivity : 0 < d/4)).mpr ?_)
    change d/4 ≤ cap (B i)
    linarith
  · obtain ⟨j,hj⟩ := exists_ne i
    have hs := h.lower {i} ⟨singleton_nonempty _, j, hj⟩
    rw [block_single,block_single] at hs
    exact (min_le_left _ _).trans ((hi i).trans hs)

set_option maxHeartbeats 2000000 in
theorem feasible_ball (ex : Existence) (h : Feasible A d B)
    (hd : ∀ i, D ≤ level (B i)) :
    ∀ i, B i ⊆ closedBall 0 (extent (level (⋃ i, A i)) D) := by
  intro i z hz
  obtain ⟨j,hj⟩ := mem_iUnion.mp h.zero
  obtain ⟨μ,U,c,_⟩ := h.center
  exact parts_bounded ex c (h.pieces i) (h.pieces j) (subset_iUnion B i)
    (subset_iUnion B j) h.upper (hd i) (hd j) hz hj

set_option maxHeartbeats 2000000 in
theorem feasible_diam (ex : Existence) (h : Feasible A d B)
    (hd : ∀ i, D ≤ level (B i)) : ∀ i, exp D ≤ diam (B i) := by
  intro i
  obtain ⟨μ,U,c⟩ := (h.pieces i).family.cert ex
  exact (exp_le_exp.mpr (hd i)).trans (c.le_diam (h.pieces i).1 (h.pieces i).2.2)

set_option maxHeartbeats 2000000 in
theorem piece_of_tile {a : ℝ} (ha : 0 < a) (K : Tile) (h : IsConnected (K : Set ℂ))
    (hd : a ≤ diam (K : Set ℂ)) : Piece (K : Set ℂ) := by
  refine ⟨K.isCompact,h,?_⟩
  by_contra hn
  have hz := Set.not_nontrivial_iff.mp hn
  have hh : diam (K : Set ℂ) ≤ 0 :=
    diam_le_of_forall_dist_le le_rfl fun _ hx _ hy => by rw [hz hx hy,dist_self]
  exact ha.not_ge (hd.trans hh)

set_option maxHeartbeats 2000000 in
theorem thick_union {a : ℝ} (ha : 0 < a)
    (h : ∀ i, Piece (A i)) (hd : ∀ i, a ≤ diam (A i)) :
    Thick (⋃ i, A i) (a/3) := by
  intro x hx r hr
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨y,hy,he⟩ := thick_of_diam (h i).2.1 ha (hd i) x hi r hr
  exact ⟨y, mem_iUnion.mpr ⟨i,hy⟩,he⟩

end ECover
end

end

section

/- Continuity on subfamilies and limits of competitors. -/

open MeasureTheory Set Filter Topology TopologicalSpace Metric Real
noncomputable section
namespace ECover

variable {ι : Type} [Finite ι] [Nonempty ι]
  {A : ℕ → ι → Tile} {B : ι → Tile} {a R : ℝ}

def unpack (B : ι → Tile) (i : ι) : Set ℂ := B i

set_option maxHeartbeats 2000000 in
theorem union_stability (st : Stability)
    (ht : ∀ i, Tendsto (fun n => A n i) atTop (𝓝 (B i)))
    (ha : 0 < a) (hs : ∀ n i, Piece (unpack (A n) i)) (hb : ∀ i, Piece (unpack B i))
    (hd : ∀ n i, a ≤ diam (unpack (A n) i)) (he : ∀ i, a ≤ diam (unpack B i))
    (hr : ∀ n i, unpack (A n) i ⊆ closedBall 0 R)
    (hr' : ∀ i, unpack B i ⊆ closedBall 0 R)
    {μ : ℕ → Measure ℂ} {U : ℕ → ℂ → ℝ} {ν : Measure ℂ} {V : ℂ → ℝ}
    (hm : ∀ n, Cert (⋃ i, unpack (A n) i) (μ n) (U n) (level (⋃ i, unpack (A n) i)))
    (hv : Cert (⋃ i, unpack B i) ν V (level (⋃ i, unpack B i))) :
    Tendsto (fun n => level (⋃ i, unpack (A n) i)) atTop (𝓝 (level (⋃ i, unpack B i))) ∧
    Tendsto (fun n => cen (μ n)) atTop (𝓝 (cen ν)) := by
  have hf := family_union hb
  have hg (n : ℕ) := family_union (hs n)
  exact st _ _ _ _ _ _ _ _ (a/3) R
    (fun n => (hg n).compact) (fun n => (hg n).nonempty) hf.compact hf.nonempty
    (by positivity) (fun n => thick_union ha (hs n) (hd n)) (thick_union ha hb he)
    (fun n => iUnion_subset (hr n)) (iUnion_subset hr')
    (tendsto_iff_dist_tendsto_zero.mp (union_limit ht)) hm hv

set_option maxHeartbeats 2000000 in
theorem union_level_limit (ex : Existence) (st : Stability)
    (ht : ∀ i, Tendsto (fun n => A n i) atTop (𝓝 (B i)))
    (ha : 0 < a) (hs : ∀ n i, Piece (unpack (A n) i)) (hb : ∀ i, Piece (unpack B i))
    (hd : ∀ n i, a ≤ diam (unpack (A n) i)) (he : ∀ i, a ≤ diam (unpack B i))
    (hr : ∀ n i, unpack (A n) i ⊆ closedBall 0 R)
    (hr' : ∀ i, unpack B i ⊆ closedBall 0 R) :
    Tendsto (fun n => level (⋃ i, unpack (A n) i)) atTop (𝓝 (level (⋃ i, unpack B i))) := by
  choose μ U hm using fun n => (family_union (hs n)).cert ex
  obtain ⟨ν,V,hv⟩ := (family_union hb).cert ex
  exact (union_stability st ht ha hs hb hd he hr hr' hm hv).1

set_option maxHeartbeats 2000000 in
theorem feasible_limit (ex : Existence) (st : Stability)
    {C : ι → Set ℂ} {d : ℝ}
    (ht : Tendsto A atTop (𝓝 B))
    (ha : 0 < a) (h : ∀ n, Feasible C d (unpack (A n)))
    (hd : ∀ n i, a ≤ diam (unpack (A n) i))
    (hr : ∀ n i, unpack (A n) i ⊆ closedBall 0 R)
    (hr' : ∀ i, unpack B i ⊆ closedBall 0 R) :
    Feasible C d (unpack B) ∧
      Tendsto (fun n => level (⋃ i, unpack (A n) i)) atTop (𝓝 (level (⋃ i, unpack B i))) := by
  have ht' := tendsto_pi_nhds.mp ht
  have he (i : ι) : a/2 ≤ diam (unpack B i) := diam_limit (ht' i) ha fun n => hd n i
  have hb (i : ι) : Piece (unpack B i) :=
    piece_of_tile (half_pos ha) (B i) (connected_limit (ht' i)
      (fun n => ((h n).pieces i).2.1)) (he i)
  have hd' (n : ℕ) (i : ι) : a/2 ≤ diam (unpack (A n) i) :=
    (half_le_self ha.le).trans (hd n i)
  choose μ U hμ hc using fun n => (h n).center
  obtain ⟨ν,V,hν⟩ := (family_union hb).cert ex
  obtain ⟨hlev,hcen⟩ := union_stability st ht' (half_pos ha)
    (fun n => (h n).pieces) hb hd' he hr hr' hμ hν
  refine ⟨⟨hb, ?_, le_of_tendsto hlev (Eventually.of_forall fun n => (h n).upper),
    ?_, ν, V, hν, ?_⟩,hlev⟩
  · have hh : ∀ᶠ n in atTop, ((tilesUnion (A n) : Set ℂ) ∩ {0}).Nonempty :=
      Eventually.of_forall fun n => ⟨0,(h n).zero,rfl⟩
    obtain ⟨x,hx,hx'⟩ := (TopologicalSpace.NonemptyCompacts.isClosed_inter_nonempty_of_isClosed
      (isClosed_singleton (x := (0:ℂ)))).mem_of_tendsto (union_limit ht') hh
    exact (show x = 0 from hx') ▸ (show x ∈ ⋃ i, unpack B i from hx)
  · intro S hS
    let : Nonempty S := hS.1.to_subtype
    have hlevS := union_level_limit (A:=fun n (i:S) => A n i) (B:=fun i:S => B i)
      ex st (fun i => ht' i) (half_pos ha) (fun n i => (h n).pieces i)
      (fun i => hb i) (fun n i => hd' n i) (fun i => he i)
      (fun n i => hr n i) (fun i => hr' i)
    exact ge_of_tendsto hlevS (Eventually.of_forall fun n => (h n).lower S hS)
  · exact ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hcen)
      (Eventually.of_forall hc)

end ECover
end

end

section

/- Existence of a capacity minimizer without smoothness assumptions. -/
open MeasureTheory Set Filter Topology TopologicalSpace Metric Real
noncomputable section

namespace ECover

variable {ι : Type} [Finite ι] [Nonempty ι]

set_option maxHeartbeats 2000000 in
theorem attain (ex : Existence) (st : Stability) {C : ι → Set ℂ} {d : ℝ}
    (hd : 0 < d) (hc : Feasible C d C) :
    ∃ B, Feasible C d B ∧
      ∀ B', Feasible C d B' → level (⋃ i, B i) ≤ level (⋃ i, B' i) := by
  obtain ⟨D,hD⟩ := feasible_lower ex hd C
  let S := {x : ℝ | ∃ B, Feasible C d B ∧ level (⋃ i, B i) = x}
  have hs : S.Nonempty := ⟨_,C,hc,rfl⟩
  have hl : BddBelow S := by
    refine ⟨D,?_⟩
    rintro x ⟨B,hB,rfl⟩
    let i := Classical.arbitrary ι
    obtain ⟨μ,U,c⟩ := (hB.pieces i).family.cert ex
    obtain ⟨ν,V,c',_⟩ := hB.center
    exact (hD B hB i).trans (level_le c c' (subset_iUnion B i))
  obtain ⟨u,_,hu,hsu⟩ := exists_seq_tendsto_sInf hs hl
  choose A ha heq using hsu
  let R := extent (level (⋃ i, C i)) D
  let B : ℕ → ι → Tile := fun n i =>
    ⟨⟨A n i,((ha n).pieces i).1⟩,((ha n).pieces i).2.1.nonempty⟩
  let W := {K : Tile | (K : Set ℂ) ⊆ closedBall 0 R}
  have hw : IsCompact W :=
    TopologicalSpace.NonemptyCompacts.isCompact_subsets_of_isCompact (isCompact_closedBall _ _)
  have hb : ∀ n i, B n i ∈ W := fun n => feasible_ball ex (ha n) (hD _ (ha n))
  obtain ⟨F,hF,φ,hφ,ht⟩ := (isCompact_univ_pi (s:=fun _ : ι => W)
    (fun _ => hw)).tendsto_subseq (x:=B) (fun n i _ => hb n i)
  obtain ⟨hj,hv⟩ := feasible_limit (C:=C) (R:=R) ex st ht (exp_pos D)
    (fun n => ha (φ n)) (fun n => feasible_diam ex (ha (φ n)) (hD _ (ha (φ n))))
    (fun n => hb (φ n)) (fun i => hF i (mem_univ i))
  have hmin : level (⋃ i, unpack F i) = sInf S := by
    apply tendsto_nhds_unique hv
    exact (hu.comp hφ.tendsto_atTop).congr' (Eventually.of_forall fun n => (heq (φ n)).symm)
  refine ⟨unpack F,hj,?_⟩
  intro B' hB'
  rw [hmin]
  exact csInf_le hl ⟨B',hB',rfl⟩

end ECover
end

end

section

/- The truncated potential has a global minimum within twice the cutoff of the support. -/
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
noncomputable section

namespace ECover

variable {μ : Measure ℂ} {f g : ℂ → ℝ} {z : ℂ} {h : ℝ}

set_option maxHeartbeats 2000000 in
theorem ringLaw_eqOn (hf : Continuous f) (hg : Continuous g)
    (he : f =ᵐ[ringLaw z h] g) : EqOn f g (Metric.sphere z |h|) := by
  have he' : ∀ᵐ x ∂Measure.map (circleMap z h) (volume.restrict (Ioc 0 (2*π))), f x = g x :=
    (Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)).mp he
  have hm : (f ∘ circleMap z h) =ᵐ[volume.restrict (Ioc 0 (2*π))] (g ∘ circleMap z h) :=
    ae_of_ae_map (measurable_circleMap z h).aemeasurable he'
  have heq := Measure.eqOn_Ioc_of_ae_eq volume hm
    (hf.comp (continuous_circleMap _ _)).continuousOn
    (hg.comp (continuous_circleMap _ _)).continuousOn
  rw [← image_circleMap_Ioc]
  rintro _ ⟨θ,hθ,rfl⟩
  exact heq hθ

set_option maxHeartbeats 2000000 in
theorem sphere_eq_min (hf : Continuous f) (hz : ∀ w, f z ≤ f w)
    (he : (∫ w, f w ∂ringLaw z h) = f z) :
    ∀ w ∈ Metric.sphere z |h|, f z = f w := by
  have hae : (fun _ : ℂ => f z) =ᵐ[ringLaw z h] f := by
    apply (integral_eq_iff_of_ae_le (integrable_const _)
      (int_cont (ringLaw_bounded z h) hf) (Eventually.of_forall hz)).mp
    simp [he]
  exact fun _ hw => ringLaw_eqOn continuous_const hf hae hw

set_option maxHeartbeats 2000000 in
theorem pot_ringLaw_far (hh : 0 < h) {w : ℂ} (hw : 2*h ≤ ‖z-w‖) :
    pot h (ringLaw z h) w = cut h (z-w) := by
  rw [← ringLaw_log z hh w]
  apply integral_congr_ae
  filter_upwards [ringLaw_sphere z h] with x hx
  have hxz : ‖z-x‖ = h := by
    rw [norm_sub_rev, mem_sphere_iff_norm.mp hx, abs_of_pos hh]
  have hdist : h ≤ ‖x-w‖ := by
    linarith [norm_sub_le_norm_sub_add_norm_sub z x w]
  rw [cut_symm h w x, cut, max_eq_right hdist]

set_option maxHeartbeats 2000000 in
theorem pot_mean_far [IsFiniteMeasure μ] (hb : ∃ R : ℝ, ∀ᵐ w ∂μ, ‖w‖ ≤ R)
    (hh : 0 < h) (hd : ∀ᵐ w ∂μ, 2*h ≤ ‖z-w‖) :
    (∫ x, pot h μ x ∂ringLaw z h) = pot h μ z := by
  rw [pot_swap hb (ringLaw_bounded z h) hh]
  exact integral_congr_ae (hd.mono fun _ hw => pot_ringLaw_far hh hw)

set_option maxHeartbeats 2000000 in
theorem compact_pot_sublevel [IsProbabilityMeasure μ]
    (hb : ∃ R : ℝ, ∀ᵐ w ∂μ, ‖w‖ ≤ R) (hh : 0 < h) (b : ℝ) :
    IsCompact {x | pot h μ x ≤ b} := by
  obtain ⟨R,hR⟩ := hb
  have hc := continuous_pot (μ := μ) ⟨R,hR⟩ hh
  apply (isCompact_closedBall (0 : ℂ) (R+exp (b+1))).of_isClosed_subset
    (isClosed_le hc continuous_const)
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! hlarge
  have hlow : ∀ᵐ w ∂μ, b+1 ≤ cut h (x-w) := by
    filter_upwards [hR] with w hw
    have hn : exp (b+1) ≤ ‖x-w‖ := by linarith [norm_le_norm_sub_add x w]
    simpa only [cut, log_exp] using
      log_le_log (exp_pos (b+1)) (hn.trans (le_max_right h _))
  have hle := integral_mono_ae (integrable_const (b+1)) (int_cut (μ := μ) ⟨R,hR⟩ hh x) hlow
  have he : b+1 ≤ pot h μ x := by simpa [pot] using hle
  exact (show b+1 > b by linarith).not_ge (he.trans hx)

set_option maxHeartbeats 2000000 in
theorem pot_near_min [IsProbabilityMeasure μ]
    (hb : ∃ R : ℝ, ∀ᵐ w ∂μ, ‖w‖ ≤ R) (hh : 0 < h) :
    ∃ z, (∀ y, pot h μ z ≤ pot h μ y) ∧ ∃ x ∈ μ.support, ‖z-x‖ ≤ 2*h := by
  let f := pot h μ
  have hc : Continuous f := continuous_pot hb hh
  have hne : {y | f y ≤ f 0}.Nonempty := ⟨(0:ℂ),show f 0 ≤ f 0 from le_rfl⟩
  obtain ⟨a,ha,hmin⟩ := (compact_pot_sublevel hb hh (f 0)).exists_isMinOn hne hc.continuousOn
  have hm : ∀ y, f a ≤ f y := by
    intro y
    rcases le_total (f y) (f 0) with hy|hy
    · exact hmin hy
    · exact le_trans ha hy
  have hne' : {y | f y ≤ f a}.Nonempty := ⟨a,show f a ≤ f a from le_rfl⟩
  obtain ⟨z,hz,hmax⟩ := (compact_pot_sublevel hb hh (f a)).exists_isMaxOn hne'
    Complex.continuous_im.continuousOn
  have hmz : ∀ y, f z ≤ f y := fun y => le_trans hz (hm y)
  refine ⟨z,hmz,?_⟩
  by_contra! hfar
  have hd : ∀ᵐ w ∂μ, 2*h ≤ ‖z-w‖ :=
    (show ∀ᵐ w ∂μ, w ∈ μ.support from Measure.support_mem_ae).mono
      fun w hw => (hfar w hw).le
  have he := sphere_eq_min hc hmz (pot_mean_far hb hh hd)
  have hy := he _ (circleMap_mem_sphere' z h (π/2))
  have hv := hmax (show circleMap z h (π/2) ∈ {y | f y ≤ f a} from hy.symm.le.trans hz)
  rw [circleMap_pi_div_two] at hv
  change (z + h * Complex.I).im ≤ z.im at hv
  simp at hv
  linarith

end ECover
end

end

section

/- Filling the minimum set and its connected components. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

variable {K : Set ℂ} {μ : Measure ℂ} {U : ℂ → ℝ} {M : ℝ}

set_option maxHeartbeats 2000000 in
theorem Regular.isCompact_le (h : Regular μ U) (N : ℝ) : IsCompact {x | U x ≤ N} := by
  obtain ⟨R,hR⟩ := h.bounded
  apply (isCompact_closedBall (0 : ℂ) (R + exp (N+1))).of_isClosed_subset
    (isClosed_le h.cont continuous_const)
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! hbig
  have hs : ∀ᵐ w ∂μ, exp (N+1) ≤ ‖z-w‖ := by
    filter_upwards [hR] with w hw
    linarith [norm_le_norm_sub_add z w]
  exact (show N < N+1 by linarith).not_ge ((h.ge_away z hs).trans hz)

set_option maxHeartbeats 2000000 in
theorem Regular.away (h : Regular μ U) {x : ℂ} {r : ℝ}
    (hr : 0 < r) (hd : ∀ᵐ w ∂μ, r ≤ ‖x-w‖) : U x = pot r μ x := by
  have he : (fun s => pot s μ x) =ᶠ[𝓝[>] (0:ℝ)] fun _ => pot r μ x := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with s hs
    apply integral_congr_ae
    filter_upwards [hd] with w hw
    simp only [cut,max_eq_right hw, max_eq_right ((le_of_lt hs).trans hw)]
  exact tendsto_nhds_unique ((h.lim.tendsto_at x).congr' he) tendsto_const_nhds

set_option maxHeartbeats 2000000 in
theorem Regular.ring_far (h : Regular μ U) {x : ℂ} {r : ℝ}
    (hr : 0 < r) (hd : ∀ᵐ w ∂μ, r ≤ ‖x-w‖) :
    (∫ z, U z ∂ringLaw x r) = U x := by
  rw [integral_ringLaw h.cont.measurable, h.circle hr]
  exact (h.away hr hd).symm

set_option maxHeartbeats 2000000 in
theorem Regular.min_ball (h : Regular μ U) (hK : IsClosed K)
    (hon : ∀ᵐ w ∂μ, w ∈ K) {x : ℂ} (hx : x ∉ K)
    (hmin : ∀ y, U x ≤ U y) :
    ∃ r > 0, ∀ z ∈ ball x r, U x = U z := by
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hK.isOpen_compl x hx
  refine ⟨r,hr,?_⟩
  intro z hz
  by_cases he : z = x
  · rw [he]
  have ht := dist_pos.mpr he
  have hd : ∀ᵐ w ∂μ, dist z x ≤ ‖x-w‖ := by
    filter_upwards [hon] with w hw
    have hle : r ≤ dist w x := le_of_not_gt fun h' => hs (mem_ball.mpr h') hw
    rw [dist_comm w x,dist_eq_norm] at hle
    exact (mem_ball.mp hz).le.trans hle
  exact sphere_eq_min h.cont hmin (h.ring_far ht hd) z (by rw [abs_of_pos ht]; exact rfl)

def Full (K : Set ℂ) (U : ℂ → ℝ) (M : ℝ) : Prop :=
  ∀ x, U x = M → x ∈ K

set_option maxHeartbeats 2000000 in
theorem Cert.support_frontier (c : Cert K μ U M) (hf : Full K U M) (hk : IsCompact K) :
    frontier K ⊆ μ.support := by
  let := c.prob
  intro x hx
  have hxk := hk.isClosed.closure_eq ▸ (show x ∈ closure K from hx.1)
  by_contra hn
  obtain ⟨r,hr,hs⟩ := c.toRegular.min_ball Measure.isClosed_support
    Measure.support_mem_ae hn (fun y => (c.eq x hxk).le.trans (c.low y))
  apply hx.2
  apply mem_interior_iff_mem_nhds.mpr
  exact mem_of_superset (ball_mem_nhds x hr) fun z hz => hf z ((hs z hz).symm.trans (c.eq x hxk))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/239d1aef4f58100cd864b100c7289cb969a4fa30/proofs/Erdos1048.erdos_1048.variants.r_le_one.lean#L17-L22 (via LTS Wiki)
set_option maxHeartbeats 2000000 in
lemma closure_inter_comp {S : Set ℂ} {z : ℂ} (hz : z ∈ S) :
    closure (connectedComponentIn S z) ∩ S ⊆ connectedComponentIn S z := by
  have hpre : IsPreconnected (closure (connectedComponentIn S z) ∩ S) :=
    (isConnected_connectedComponentIn_iff.mpr hz).isPreconnected.subset_closure
      (fun _ h => ⟨subset_closure h, connectedComponentIn_subset S z h⟩) inter_subset_left
  exact hpre.subset_connectedComponentIn ⟨subset_closure (mem_connectedComponentIn hz), hz⟩ inter_subset_right

set_option maxHeartbeats 2000000 in
theorem compact_component (h : IsCompact K) {x : ℂ} (hx : x ∈ K) :
    IsCompact (connectedComponentIn K x) := by
  apply h.of_isClosed_subset _ (connectedComponentIn_subset K x)
  apply isClosed_of_closure_subset
  intro y hy
  exact closure_inter_comp hx ⟨hy,closure_minimal (connectedComponentIn_subset _ _) h.isClosed hy⟩

set_option maxHeartbeats 2000000 in
theorem Cert.filled (c : Cert K μ U M) :
    Cert {z | U z = M} μ U M :=
  { c with
    onK := c.onK.mono fun z hz => c.eq z hz
    eq := fun _ hx => hx }

set_option maxHeartbeats 2000000 in
theorem Cert.filled_compact (c : Cert K μ U M) :
    IsCompact {z | U z = M} :=
  (c.toRegular.isCompact_le M).of_isClosed_subset
    (isClosed_eq c.cont continuous_const) fun _ hz => le_of_eq hz

set_option maxHeartbeats 2000000 in
theorem Cert.attach (c : Cert K μ U M) (hk : IsCompact K) {x : ℂ} (hx : U x = M) :
    ∃ y ∈ K, y ∈ connectedComponentIn {z | U z = M} x := by
  let F := {z | U z = M}
  let C := connectedComponentIn F x
  have hxF : x ∈ F := hx
  have hxC : x ∈ C := mem_connectedComponentIn hxF
  have hc : IsCompact C := compact_component c.filled_compact hxF
  by_contra! hno
  have hop : IsOpen C := by
    apply Metric.isOpen_iff.mpr
    intro y hy
    have hnot : y ∉ K := fun h => hno y h hy
    have he : U y = M := connectedComponentIn_subset F x hy
    obtain ⟨r,hr,hb⟩ := c.toRegular.min_ball hk.isClosed c.onK hnot
      (fun w => he.le.trans (c.low w))
    have hsub : ball y r ⊆ F := fun w hw => (hb w hw).symm.trans he
    refine ⟨r,hr,?_⟩
    have hsame : C = connectedComponentIn F y := connectedComponentIn_eq hy
    rw [hsame]
    exact (convex_ball y r).isPreconnected.subset_connectedComponentIn (mem_ball_self hr) hsub
  have hh : C = univ := IsClopen.eq_univ ⟨hc.isClosed,hop⟩ ⟨x,hxC⟩
  let := c.prob
  obtain ⟨y,hy⟩ := c.onK.exists
  exact hno y hy (show y ∈ C by rw [hh]; exact mem_univ _)

end ECover
end

end

section

/- Reindexing through the full components of a minimizer. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

variable {ι β : Type} {A : ι → Set ℂ} {B : β → Set ℂ} {r s : ℝ}

set_option maxHeartbeats 2000000 in
theorem split_mono {B : ι → Set ℂ} (hs : Split B cap r)
    (hh : ∀ S, Proper S → cap (Block A S) ≤ cap (Block B S)) (hrs : r ≤ s) :
    Split A cap s := by
  obtain ⟨γ,fg,J,hJ,he,hb⟩ := hs
  exact ⟨γ,fg,J,hJ,he,(Finset.sum_le_sum fun j _ => hh _ (hJ j)).trans (hb.trans hrs)⟩

set_option maxHeartbeats 2000000 in
theorem proper_preimage {f : ι → β} (hf : Function.Surjective f)
    {S : Set β} (hp : Proper S) : Proper (f ⁻¹' S) := by
  obtain ⟨⟨a,ha⟩,b,hb⟩ := hp
  obtain ⟨x,rfl⟩ := hf a
  obtain ⟨y,rfl⟩ := hf b
  exact ⟨⟨x,ha⟩,y,hb⟩

set_option maxHeartbeats 2000000 in
theorem split_pull [Finite ι] [Finite β] (ex : Existence) (hA : ∀ i, Piece (A i))
    (hB : ∀ j, Piece (B j)) {f : ι → β} (hf : Function.Surjective f)
    (h : ∀ i, A i ⊆ B (f i)) (hs : Split B cap r) : Split A cap r := by
  obtain ⟨γ,fg,J,hJ,he,hb⟩ := hs
  have hh := fun j => proper_preimage hf (hJ j)
  refine ⟨γ,fg,fun j => f ⁻¹' J j, hh, fun i => he (f i), ?_⟩
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) hb
  apply cap_mono ex (family_block hA (hh j).1) (family_block hB (hJ j).1)
  exact iUnion_subset fun i => (h i).trans (subset_iUnion
    (fun x : J j => B x) (⟨f i,i.property⟩ : J j))

set_option maxHeartbeats 2000000 in
theorem filled_labels [Finite ι] [Nonempty ι] {μ : Measure ℂ} {U : ℂ → ℝ} {M : ℝ}
    (hA : ∀ i, Piece (A i)) (c : Cert (⋃ i, A i) μ U M) :
    ∃ B : ι → Set ℂ, (∀ i, Piece (B i)) ∧ (∀ i, A i ⊆ B i) ∧
      (⋃ i, B i) = {z | U z = M} ∧
      (∀ i j, (B i ∩ B j).Nonempty → B i = B j) := by
  choose a ha using fun i => (hA i).2.1.nonempty
  let F := {z | U z = M}
  have hsub (i) : A i ⊆ F := fun z hz => c.eq z (mem_iUnion.mpr ⟨i,hz⟩)
  let B := fun i => connectedComponentIn F (a i)
  have hin (i) : A i ⊆ B i :=
    (hA i).2.1.isPreconnected.subset_connectedComponentIn (ha i) (hsub i)
  refine ⟨B,?_,hin,?_,?_⟩
  · intro i
    have hi := hsub i (ha i)
    exact ⟨compact_component c.filled_compact hi, isConnected_connectedComponentIn_iff.mpr hi,
      (hA i).2.2.mono (hin i)⟩
  · apply Subset.antisymm (iUnion_subset fun i => connectedComponentIn_subset F (a i))
    intro z hz
    obtain ⟨y,hy,hyz⟩ := c.attach (family_union hA).compact hz
    obtain ⟨i,hy'⟩ := mem_iUnion.mp hy
    have he : connectedComponentIn F z = B i :=
      (connectedComponentIn_eq hyz).trans (connectedComponentIn_eq (hin i hy')).symm
    apply mem_iUnion.mpr
    exact ⟨i, (Set.ext_iff.mp he z).mp (mem_connectedComponentIn (show z ∈ F from hz))⟩
  · rintro i j ⟨z,hi,hj⟩
    exact (connectedComponentIn_eq hi).trans (connectedComponentIn_eq hj).symm

set_option maxHeartbeats 2000000 in
theorem image_pieces [Fintype ι] [Nonempty ι] (hA : ∀ i, Piece (A i))
    (hn : ¬Function.Injective A) :
    ∃ (β : Type) (_ : Fintype β) (_ : Nonempty β) (B : β → Set ℂ) (f : ι → β),
      Fintype.card β < Fintype.card ι ∧ Function.Surjective f ∧ (∀ j, Piece (B j)) ∧
      (∀ i, A i = B (f i)) ∧ (⋃ i, A i) = ⋃ j, B j := by
  classical
  let f : ι → range A := fun i => ⟨A i,i,rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨_,i,rfl⟩
    exact ⟨i,rfl⟩
  have hnf : ¬ Function.Injective f := fun hi => hn fun _ _ he => hi (Subtype.ext he)
  let : Nonempty (range A) := ⟨f (Classical.arbitrary ι)⟩
  refine ⟨range A,inferInstance,inferInstance,Subtype.val,f,
    Fintype.card_lt_of_surjective_not_injective f hf hnf,hf,?_,fun _ => rfl,?_⟩
  · rintro ⟨_,i,rfl⟩
    exact hA i
  · apply Subset.antisymm
    · exact iUnion_subset fun i => subset_iUnion (fun j : range A => j.val) (f i)
    · apply iUnion_subset
      rintro ⟨_,i,rfl⟩
      exact subset_iUnion A i

end ECover
end

end

section

/- The minimum principle for either a centroid disk or a cover by proper subfamilies. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

def Apart {ι : Type} (B : ι → Set ℂ) : Prop :=
  ∀ i j, i ≠ j → Disjoint (B i) (B j)

def Horizontal : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (A : ι → Set ℂ) (μ : Measure ℂ) (U : ℂ → ℝ),
    (∀ i, Piece (A i)) → Apart A → (0 : ℂ) ∈ ⋃ i, A i →
    Cert (⋃ i, A i) μ U (level (⋃ i, A i)) →
    (∀ z ∈ ⋃ i, A i, z.im = 0) →
    2 * cap (⋃ i, A i) < (cen μ).re → Split A cap (cap (⋃ i, A i))

def Improvement : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (A : ι → Set ℂ) (μ : Measure ℂ) (U : ℂ → ℝ),
    (∀ i, Piece (A i)) → Apart A → (0 : ℂ) ∈ ⋃ i, A i →
    Cert (⋃ i, A i) μ U (level (⋃ i, A i)) →
    Full (⋃ i, A i) U (level (⋃ i, A i)) →
    (∃ z ∈ ⋃ i, A i, z.im ≠ 0) →
    ∃ B, Feasible A (cen μ).re B ∧ level (⋃ i, B i) < level (⋃ i, A i)

def RealDichotomy : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (A : ι → Set ℂ) (μ : Measure ℂ) (U : ℂ → ℝ),
    (∀ i, Piece (A i)) → (0 : ℂ) ∈ ⋃ i, A i →
    Cert (⋃ i, A i) μ U (level (⋃ i, A i)) →
    2 * cap (⋃ i, A i) < (cen μ).re → Split A cap (cap (⋃ i, A i))

variable {ι : Type} {A B C : ι → Set ℂ} {d e : ℝ}

set_option maxHeartbeats 2000000 in
theorem Feasible.trans (hb : Feasible A d B) (hc : Feasible B e C) (h : d ≤ e) :
    Feasible A d C := by
  obtain ⟨μ,U,q,hq⟩ := hc.center
  exact ⟨hc.pieces,hc.zero,hc.upper.trans hb.upper,
    fun S hs => (hb.lower S hs).trans (hc.lower S hs), μ,U,q,h.trans hq⟩

set_option maxHeartbeats 2000000 in
theorem Feasible.transfer (h : Feasible A d B) (hs : Split B cap (cap (⋃ i, B i))) :
    Split A cap (cap (⋃ i, A i)) :=
  split_mono hs (fun S hp => exp_le_exp.mpr (h.lower S hp)) (exp_le_exp.mpr h.upper)

set_option maxHeartbeats 2000000 in
theorem Feasible.fill [Finite ι] [Nonempty ι] (ex : Existence) (h : Feasible A d B) :
    ∃ C, Feasible A d C ∧ level (⋃ i, C i) = level (⋃ i, B i) ∧
      (∀ i j, (C i ∩ C j).Nonempty → C i = C j) ∧ ∃ μ U,
      Cert (⋃ i, C i) μ U (level (⋃ i, C i)) ∧ d ≤ (cen μ).re ∧
      Full (⋃ i, C i) U (level (⋃ i, C i)) := by
  obtain ⟨μ,U,c,hd⟩ := h.center
  obtain ⟨C,hC,hs,he,hj⟩ := filled_labels h.pieces c
  have cf : Cert (⋃ i, C i) μ U (level (⋃ i, B i)) := he.symm ▸ c.filled
  have hl := cf.level_eq
  have cf' : Cert (⋃ i, C i) μ U (level (⋃ i, C i)) := by rw [hl]; exact cf
  have hz : (0 : ℂ) ∈ ⋃ i, C i := iUnion_mono hs h.zero
  have hfull : Full (⋃ i, C i) U (level (⋃ i, C i)) := by
    rw [hl, he]
    exact fun _ hx => hx
  refine ⟨C,⟨hC,hz,hl.le.trans h.upper,?_,μ,U,cf',hd⟩,hl,hj,μ,U,cf',hd,hfull⟩
  intro S hS
  refine (h.lower S hS).trans ?_
  have hm := cap_mono ex (family_block h.pieces hS.1) (family_block hC hS.1)
    (iUnion_mono fun i : S => hs i)
  exact exp_le_exp.mp hm

set_option maxHeartbeats 2000000 in
theorem real_dichotomy (ex : Existence) (st : Stability) (hor : Horizontal) (imp : Improvement) :
    RealDichotomy := by
  classical
  have go (n : ℕ) :
      ∀ (ι : Type) [Fintype ι] [Nonempty ι] (A : ι → Set ℂ) (μ : Measure ℂ) (U : ℂ → ℝ),
      Fintype.card ι = n → (∀ i, Piece (A i)) → (0 : ℂ) ∈ ⋃ i, A i →
      Cert (⋃ i, A i) μ U (level (⋃ i, A i)) →
      2 * cap (⋃ i, A i) < (cen μ).re → Split A cap (cap (⋃ i, A i)) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro ι fi ne A μ U hn ha hz c hd
      have hd' : 0 < (cen μ).re := (mul_pos zero_lt_two (cap_pos _)).trans hd
      have hc : Feasible A (cen μ).re A :=
        ⟨ha,hz,le_rfl,fun _ _ => le_rfl,μ,U,c,le_rfl⟩
      obtain ⟨B,hb,hmin⟩ := attain ex st hd' hc
      obtain ⟨C,hC,he,hj,ν,V,hv,hce,hf⟩ := hb.fill ex
      have hlarge : 2 * cap (⋃ i, C i) < (cen ν).re :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hC.upper) zero_le_two)
          (hd.trans_le hce)
      apply hC.transfer
      by_cases hinj : Function.Injective C
      · have hpair : Apart C := by
          intro i j hij
          exact disjoint_left.mpr fun z hi hj' => hij (hinj (hj i j ⟨z,hi,hj'⟩))
        by_cases hline : ∀ z ∈ ⋃ i, C i, z.im = 0
        · exact hor ι C ν V hC.pieces hpair hC.zero hv hline hlarge
        push Not at hline
        obtain ⟨Q,hQ,hlt⟩ := imp ι C ν V hC.pieces hpair hC.zero hv hf hline
        exact False.elim (hlt.not_ge (he.le.trans (hmin Q (hC.trans hQ hce))))
      · obtain ⟨β,fb,nb,D,f,hlt,hs,hD,hf',he'⟩ := image_pieces hC.pieces hinj
        have hz' := hC.zero
        rw [he'] at hz' hv hlarge
        have hdS := ih _ (hlt.trans_eq hn) β D ν V rfl hD hz' hv hlarge
        rw [← he'] at hdS
        exact split_pull ex hC.pieces hD hs (fun i => (hf' i).subset) hdS
  intro ι fi ne A μ U
  exact go _ ι A μ U rfl

end ECover
end

end

section

/- An affine error bound for the logarithmic kernel near small scales. -/
open MeasureTheory Set Filter Topology Real
noncomputable section

namespace ECover

set_option maxHeartbeats 2000000 in
/-- A pointwise comparison. Integrating the right side only requires the old energy. -/
theorem log_guard (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s x : ℝ, 0 < s → s ≤ δ → s ≤ x → log x ≤ B →
      log x - log (max (s/4) (x-2*s)) ≤ ε * (1 + B - log x) := by
  let L := exp (B - log 16 / ε)
  have hL : 0 < L := exp_pos _
  refine ⟨min (L/4) (ε*L/4), by positivity, ?_⟩
  intro s x hs hδ hsx hB
  have hx := hs.trans_le hsx
  have hd := le_min_iff.mp hδ
  let y := max (s/4) (x-2*s)
  have hy : 0 < y := lt_of_lt_of_le (by positivity : 0 < s/4) (le_max_left _ _)
  have hy1 : s/4 ≤ y := le_max_left _ _
  have hy2 : x-2*s ≤ y := le_max_right _ _
  change log x - log y ≤ _
  rw [← log_div hx.ne' hy.ne']
  rcases le_total x L with hxl|hlx
  · have hlog : log x ≤ B - log 16 / ε := (log_le_iff_le_exp hx).mpr hxl
    have hrat : x/y ≤ 16 := (div_le_iff₀ hy).mpr (by linarith)
    have hdiv : log 16 ≤ (B - log x) * ε := (div_le_iff₀ he).mp (by linarith)
    exact (log_le_log (div_pos hx hy) hrat).trans (by linarith)
  · have hly : L/2 ≤ y := by linarith [hd.1]
    have hs' : 2*s ≤ ε*y := by
      linarith [hd.2, mul_le_mul_of_nonneg_left hly he.le]
    have hrat : x/y ≤ ε+1 := (div_le_iff₀ hy).mpr (by linarith)
    refine (log_le_sub_one_of_pos (div_pos hx hy)).trans ?_
    linarith [mul_le_mul_of_nonneg_left hB he.le]

variable {h s d : ℝ}

set_option maxHeartbeats 2000000 in
theorem arcPot_far (hh : 0 < h) (hs : 0 < s) (hd : 0 ≤ d) :
    log (max (s/4) (d-s)) ≤ arcPot h s d := by
  rcases le_total (d-s) (s/4) with ha|ha
  · rw [max_eq_left ha]
    exact arcPot_ge hh hs hd
  rw [max_eq_right ha]
  have hc : Continuous (fun z => log (max h |d-arc s z|)) :=
    cont_arcKernel_comp hh s continuous_const continuous_id
  have hi := int_cont (ringLaw_bounded 0 1) hc
  have he : ∀ᵐ z ∂ringLaw 0 1, log (d-s) ≤ log (max h |d-arc s z|) := by
    filter_upwards [ringLaw_one] with z hz
    apply log_le_log (by linarith)
    exact (sub_le_sub_left (arc_mem hs hz).2 d).trans
      ((le_abs_self _).trans (le_max_right _ _))
  simpa [arcPot] using integral_mono_ae (integrable_const (log (d-s))) hi he

end ECover
end

end

section

/- Uniform estimates for finite-radius equilibrium laws, using affine kernel comparison. -/
open MeasureTheory Set Filter Topology Real
noncomputable section

namespace ECover

/-- A single logarithmic estimate controlling both orientations of the comparison. -/
def Guard (B ε δ : ℝ) := ∀ s x : ℝ, 0 < s → s ≤ δ → s ≤ x → log x ≤ B →
  log x - log (max (s/4) (x-2*s)) ≤ ε * (1 + B - log x)

variable {K : Set ℂ} {μ : Measure ℂ} {M B R h s a ε δ : ℝ}

set_option maxHeartbeats 2000000 in
theorem guard_integral [IsProbabilityMeasure μ] {f g : ℂ → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hd : ∀ᵐ z ∂μ, f z - g z ≤ ε * (1+B - f z)) :
    (∫ z, f z ∂μ) - (∫ z, g z ∂μ) ≤ ε * (1+B - (∫ z, f z ∂μ)) := by
  have hi : Integrable (fun z => ε * (1+B-f z)) μ :=
    ((integrable_const (1+B)).sub hf).const_mul ε
  have hj : Integrable (fun z => f z - g z) μ := hf.sub hg
  have hp := integral_mono_ae hj hi hd
  rw [integral_sub hf hg, integral_const_mul, integral_sub (integrable_const _) hf] at hp
  simpa using hp

set_option maxHeartbeats 2000000 in
theorem CutEq.boundLo (c : CutEq K μ M h) (hK : IsCompact K) (hh : 0 < h)
    (x : ℂ) (hs : 0 < s) (hc : ∀ r ∈ Icc 0 s, ∃ y ∈ K, ‖x-y‖ = r) :
    log (s/4) ≤ M := by
  let := c.prob
  have hb := bounded_of_law hK c.onK
  have hi : Integrable (fun w => arcPot h s ‖x-w‖) μ :=
    int_cont hb ((cont_arcPot hh s).comp (continuous_const.sub continuous_id).norm)
  have hl := integral_mono (integrable_const (log (s/4))) hi
    (fun _ => arcPot_ge hh hs (norm_nonneg _))
  exact le_trans (by simpa using hl) (c.arc_le hK hh x hs hc)

set_option maxHeartbeats 2000000 in
theorem CutEq.at_support (c : CutEq K μ M h) (hK : IsCompact K) (hh : 0 < h)
    {x : ℂ} (hx : x ∈ μ.support) : x ∈ K ∧ pot h μ x = M := by
  let := c.prob
  have hc := continuous_pot (bounded_of_law hK c.onK) hh
  exact ⟨Measure.support_subset_of_isClosed hK.isClosed c.onK hx,
    Measure.support_subset_of_isClosed (isClosed_eq hc continuous_const) c.eq hx⟩

set_option maxHeartbeats 2000000 in
theorem near_cut_le {x y w : ℂ} (hr : 0 ≤ R)
    (hR : ∀ z ∈ K, ‖z‖ ≤ R) (hs : 0 < s) (hs1 : s ≤ 1)
    (hx : x ∈ K) (hw : w ∈ K) (hd : ‖y-x‖ ≤ s) :
    cut s (y-w) ≤ log (2*R+1) := by
  have ht := norm_sub_le_norm_sub_add_norm_sub y x w
  have hu := norm_sub_le x w
  apply log_le_log (lt_of_lt_of_le hs (le_max_left _ _))
  exact max_le (by linarith) (by linarith [hR x hx, hR w hw])

set_option maxHeartbeats 2000000 in
theorem CutEq.boundHi (c : CutEq K μ M h) (hK : IsCompact K) (hh : 0 < h)
    (hh1 : h ≤ 1) (hr : 0 ≤ R) (hR : ∀ z ∈ K, ‖z‖ ≤ R) : M ≤ log (2*R+1) := by
  let := c.prob
  obtain ⟨x,hx,he⟩ := (c.onK.and c.eq).exists
  have hb := bounded_of_law hK c.onK
  have hl : ∀ᵐ w ∂μ, cut h (x-w) ≤ log (2*R+1) :=
    c.onK.mono fun w hw => near_cut_le hr hR hh hh1 hx hw (by simpa using hh.le)
  rw [← he]
  simpa [pot] using integral_mono_ae (int_cut hb hh x) (integrable_const _) hl

set_option maxHeartbeats 2000000 in
theorem CutEq.lower (c : CutEq K μ M h) (hK : IsCompact K) (hh : 0 < h)
    (hr : 0 ≤ R) (hR : ∀ z ∈ K, ‖z‖ ≤ R)
    (hg : Guard (log (2*R+1)) ε δ) (hd : h ≤ δ) (hh1 : h ≤ 1) (y : ℂ) :
    M - pot h μ y ≤ ε * (1 + log (2*R+1) - M) := by
  let := c.prob
  have hb := bounded_of_law hK c.onK
  obtain ⟨z,hz,x,hx,hzx⟩ := pot_near_min hb hh
  obtain ⟨hxK,hex⟩ := c.at_support hK hh hx
  have haux : pot h μ x - pot h μ z ≤ ε * (1 + log (2*R+1) - pot h μ x) := by
    apply guard_integral (int_cut hb hh x) (int_cut hb hh z)
    filter_upwards [c.onK] with w hw
    have hB := near_cut_le hr hR hh hh1 hxK hw (y := x) (by simpa using hh.le)
    have hl := hg h (max h ‖x-w‖) hh hd (le_max_left _ _) hB
    refine le_trans (sub_le_sub_left ?_ _) hl
    apply log_le_log (lt_of_lt_of_le (by positivity : 0 < h/4) (le_max_left _ _))
    have hdist := norm_sub_le_norm_sub_add_norm_sub x z w
    rw [norm_sub_rev x z] at hdist
    apply max_le ((show h/4 ≤ h by linarith).trans (le_max_left _ _))
    rw [sub_le_iff_le_add]
    exact max_le (by linarith [le_max_left h ‖z-w‖]) (by linarith [le_max_right h ‖z-w‖])
  rw [hex] at haux
  exact le_trans (sub_le_sub_left (hz y) _) haux

set_option maxHeartbeats 2000000 in
theorem guard_upper [IsProbabilityMeasure μ] (hk : ∀ᵐ z ∂μ, z ∈ K)
    (hu : ∀ z ∈ K, pot h μ z ≤ M) (hK : IsCompact K) (hh : 0 < h)
    (hr : 0 ≤ R) (hR : ∀ z ∈ K, ‖z‖ ≤ R)
    (hg : Guard (log (2*R+1)) ε δ)
    (hs : 0 < s) (hd : s ≤ δ) (hs1 : s ≤ 1)
    {x y : ℂ} (hx : x ∈ K) (hxy : ‖y-x‖ ≤ s)
    (hc : ∀ r ∈ Icc 0 s, ∃ z ∈ K, ‖x-z‖ = r) :
    pot s μ y - M ≤ ε * (1 + log (2*R+1) - pot s μ y) := by
  have hb := bounded_of_law hK hk
  have hi : Integrable (fun w => arcPot h s ‖x-w‖) μ :=
    int_cont hb ((cont_arcPot hh s).comp (continuous_const.sub continuous_id).norm)
  have haux : pot s μ y - (∫ w, arcPot h s ‖x-w‖ ∂μ) ≤
      ε * (1 + log (2*R+1) - pot s μ y) := by
    apply guard_integral (int_cut hb hs y) hi
    filter_upwards [hk] with w hw
    have hB := near_cut_le hr hR hs hs1 hx hw hxy
    have hl := hg s (max s ‖y-w‖) hs hd (le_max_left _ _) hB
    refine le_trans (sub_le_sub_left ?_ _) hl
    refine le_trans ?_ (arcPot_far hh hs (norm_nonneg (x-w)))
    apply log_le_log (lt_of_lt_of_le (by positivity : 0 < s/4) (le_max_left _ _))
    apply max_le (le_max_left _ _)
    apply le_trans _ (le_max_right _ _)
    rw [sub_le_iff_le_add]
    have hdist := norm_sub_le_norm_sub_add_norm_sub y x w
    exact max_le (by linarith [norm_nonneg (x-w)]) (by linarith)
  exact (sub_le_sub_left (arc_le_of_pot_le hk hu hK hh x hs hc) _).trans haux

set_option maxHeartbeats 2000000 in
theorem CutEq.upper (c : CutEq K μ M h) (hK : IsCompact K) (hh : 0 < h)
    (hr : 0 ≤ R) (hR : ∀ z ∈ K, ‖z‖ ≤ R)
    (hg : Guard (log (2*R+1)) ε δ) (he : 0 < ε)
    (hs : 0 < s) (hd : s ≤ δ) (hs1 : s ≤ 1)
    (hhs : h ≤ s) {x y : ℂ} (hx : x ∈ K) (hxy : ‖y-x‖ ≤ s)
    (hc : ∀ r ∈ Icc 0 s, ∃ z ∈ K, ‖x-z‖ = r) :
    pot s μ y - M ≤ ε * (1 + log (2*R+1) - M) := by
  let := c.prob
  have haux := guard_upper c.onK c.up hK hh hr hR hg hs hd hs1 hx hxy hc
  rcases le_total M (pot s μ y) with hm|hm
  · exact haux.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hm _) he.le)
  · exact (sub_nonpos.mpr hm).trans
      (mul_nonneg he.le (by linarith [c.boundHi hK hh (hhs.trans hs1) hr hR]))

end ECover
end

end

section

/- The same estimates apply to cutoff equilibria and continuous potential certificates. -/
open MeasureTheory Set Filter Topology Real
noncomputable section

namespace ECover

def amp (R a : ℝ) : ℝ := 1 + log (2*R+1) - log (a/4)

structure Approx (K : Set ℂ) (μ : Measure ℂ) (M a R h : ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  onK : ∀ᵐ z ∂μ, z ∈ K
  lo : log (a/4) ≤ M
  hi : M ≤ log (2*R+1)
  lower : ∀ {ε δ s : ℝ}, 0 < ε → Guard (log (2*R+1)) ε δ → 0 < s → h ≤ s →
    s ≤ δ → s ≤ 1 → ∀ y, M - pot s μ y ≤ ε * amp R a
  upper : ∀ {ε δ s : ℝ}, 0 < ε → Guard (log (2*R+1)) ε δ → 0 < s → h ≤ s →
    s ≤ δ → s ≤ 1 → s ≤ a → ∀ x ∈ K, ∀ y, ‖y-x‖ < s → pot s μ y - M ≤ ε * amp R a

variable {K : Set ℂ} {μ : Measure ℂ} {U : ℂ → ℝ} {M a R h : ℝ}

set_option maxHeartbeats 2000000 in
theorem ThinBall {x : ℂ} {r : ℝ} (ht : Thick K a) (hr : r ≤ a) (hx : x ∈ K) :
    ∀ d ∈ Icc 0 r, ∃ y ∈ K, ‖x-y‖ = d :=
  fun d hd => ht x hx d ⟨hd.1,hd.2.trans hr⟩

set_option maxHeartbeats 2000000 in
theorem CutEq.approx (c : CutEq K μ M h) (hK : IsCompact K)
    (hne : K.Nonempty) (ha : 0 < a) (ht : Thick K a)
    (hr : 0 ≤ R) (hR : ∀ z ∈ K, ‖z‖ ≤ R) (hh : 0 < h) (hh1 : h ≤ 1) :
    Approx K μ M a R h := by
  let := c.prob
  obtain ⟨x,hx⟩ := hne
  have hl := c.boundLo hK hh x ha (ht x hx)
  refine ⟨c.prob,c.onK,hl,c.boundHi hK hh hh1 hr hR,?_,?_⟩
  · intro ε δ s he hg _ hhs hsδ _ y
    have h1 := c.lower hK hh hr hR hg (hhs.trans hsδ) hh1 y
    have h2 := pot_mono (bounded_of_law hK c.onK) hh hhs y
    exact (sub_le_sub_left h2 M).trans (h1.trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hl _) he.le))
  · intro ε δ s he hg hs hhs hsδ hs1 hsa z hz y hy
    exact (c.upper hK hh hr hR hg he hs hsδ hs1 hhs hz hy.le (ThinBall ht hsa hz)).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hl _) he.le)

set_option maxHeartbeats 2000000 in
theorem Cert.near_upper (c : Cert K μ U M) {η : ℝ} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ K, pot r μ z ≤ M + η := by
  have hs := Metric.tendstoUniformly_iff.mp c.lim η hη
  obtain ⟨r,hr,h⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and hs).exists
  refine ⟨r,hr,fun z hz => ?_⟩
  have he := h z
  rw [Real.dist_eq, c.eq z hz] at he
  linarith [neg_le_abs (M - pot r μ z)]

set_option maxHeartbeats 2000000 in
theorem Cert.diam_lower (c : Cert K μ U M) (hK : IsCompact K)
    (x : ℂ) (ha : 0 < a) (ht : ∀ r ∈ Icc 0 a, ∃ y ∈ K, ‖x-y‖ = r) :
    log (a/4) ≤ M := by
  let := c.prob
  by_contra! hbad
  obtain ⟨r,hr,hu⟩ := c.near_upper (half_pos (sub_pos.mpr hbad))
  have hi : Integrable (fun w => arcPot r a ‖x-w‖) μ :=
    int_cont c.bounded ((cont_arcPot hr a).comp (continuous_const.sub continuous_id).norm)
  have hl := integral_mono (integrable_const (log (a/4))) hi
    (fun _ => arcPot_ge hr ha (norm_nonneg _))
  have hj := hl.trans (arc_le_of_pot_le c.onK hu hK hr x ha ht)
  simp only [integral_const, probReal_univ, one_smul] at hj
  linarith

set_option maxHeartbeats 2000000 in
theorem Cert.approx (c : Cert K μ U M) (hK : IsCompact K)
    (hne : K.Nonempty) (ha : 0 < a) (ht : Thick K a)
    (hr : 0 ≤ R) (hR : ∀ z ∈ K, ‖z‖ ≤ R) :
    Approx K μ M a R 0 := by
  let := c.prob
  obtain ⟨x,hx⟩ := hne
  have hl := c.diam_lower hK x ha (ht x hx)
  have hu : M ≤ log (2*R+1) := by
    have h1 : ∀ᵐ w ∂μ, cut 1 (x-w) ≤ log (2*R+1) :=
      c.onK.mono fun w hw => near_cut_le hr hR zero_lt_one le_rfl hx hw (by simp)
    have hi := integral_mono_ae (int_cut c.bounded zero_lt_one x) (integrable_const _) h1
    refine ((c.low x).trans (c.toRegular.le_pot zero_lt_one x)).trans ?_
    simpa [pot] using hi
  have hpos : 0 ≤ amp R a := by unfold amp; linarith
  refine ⟨c.prob,c.onK,hl,hu,?_,?_⟩
  · intro ε δ s he _ hs _ _ _ y
    exact (sub_nonpos.mpr ((c.low y).trans (c.toRegular.le_pot hs y))).trans
      (mul_nonneg he.le hpos)
  · intro ε δ s he hg hs _ hsδ hs1 hsa z hz y hy
    by_contra! hbad
    obtain ⟨r,hr',hup⟩ := c.near_upper (half_pos (sub_pos.mpr hbad))
    have hhi := guard_upper c.onK hup hK hr' hr hR hg hs hsδ hs1 hz hy.le (ThinBall ht hsa hz)
    have hly : log (a/4) ≤ pot s μ y := hl.trans (by linarith [mul_nonneg he.le hpos])
    have hmul : ε * (1 + log (2*R+1) - pot s μ y) ≤ ε * amp R a :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left hly _) he.le
    linarith

end ECover
end

end

section

/- A global lower bound for the cutoff potentials rules out atoms. -/
open MeasureTheory Set Filter Topology Real
noncomputable section

namespace ECover

variable {μ : Measure ℂ} {M : ℝ}

set_option maxHeartbeats 2000000 in
theorem null_of_pot_lower [IsProbabilityMeasure μ]
    (hb : ∃ R : ℝ, ∀ᵐ z ∂μ, ‖z‖ ≤ R)
    (hl : ∀ s : ℝ, 0 < s → ∀ z, M ≤ pot s μ z) : NullSingletonClass μ where
  measure_singleton x := by
    by_contra hbad
    have ha : 0 < μ.real {x} := ENNReal.toReal_pos hbad (measure_ne_top μ _)
    obtain ⟨s,hs,hs1,hlog⟩ :=
      ((show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin).and
        ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)).and
          (tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot
            ((M-pot 1 μ x)/μ.real {x}))))).exists
    have hf : Integrable (({x} : Set ℂ).indicator (fun _ => -log s)) μ :=
      (integrable_const _).indicator (measurableSet_singleton _)
    have hg : Integrable (fun w => cut 1 (x-w) - cut s (x-w)) μ :=
      (int_cut hb zero_lt_one x).sub (int_cut hb hs x)
    have hle : ({x} : Set ℂ).indicator (fun _ => -log s) ≤
        (fun w => cut 1 (x-w) - cut s (x-w)) := by
      intro w
      by_cases he : w = x
      · subst w
        simp [cut, max_eq_left hs.le]
      · rw [Set.indicator_of_notMem (show w ∉ ({x} : Set ℂ) from he)]
        exact sub_nonneg.mpr (cut_mono hs hs1.le _)
    have hi := integral_mono hf hg hle
    rw [integral_indicator_const _ (measurableSet_singleton x), smul_eq_mul,
      integral_sub (int_cut hb zero_lt_one x) (int_cut hb hs x)] at hi
    change μ.real {x} * -log s ≤ pot 1 μ x - pot s μ x at hi
    linarith only [hi, (lt_div_iff₀ ha).mp hlog, hl s hs x]

end ECover
end

end

section

/- Removing the cutoff from the uniform bounds. -/
open MeasureTheory Set Filter Topology Real
noncomputable section

namespace ECover

variable {K : Set ℂ} {μ : Measure ℂ} {M a R ε δ s r : ℝ}

set_option maxHeartbeats 2000000 in
theorem Approx.pos_amp {h : ℝ} (c : Approx K μ M a R h) : 0 < amp R a := by
  unfold amp
  linarith [c.lo,c.hi]

set_option maxHeartbeats 2000000 in
theorem Approx.lo_pot (c : Approx K μ M a R 0) (hK : IsCompact K)
    (s : ℝ) (hs : 0 < s) (z : ℂ) : M ≤ pot s μ z := by
  let := c.prob
  by_contra! h
  let η := (M - pot s μ z) / (2 * amp R a)
  have he : 0 < η := div_pos (sub_pos.mpr h) (mul_pos zero_lt_two c.pos_amp)
  have hid : η * (2*amp R a) = M - pot s μ z :=
    div_mul_cancel₀ _ (mul_pos zero_lt_two c.pos_amp).ne'
  obtain ⟨δ,hd,hg⟩ := log_guard (log (2*R+1)) he
  let d := min s (min δ 1)
  have hp : 0 < d := lt_min hs (lt_min hd zero_lt_one)
  have hds : d ≤ s := min_le_left _ _
  have hδ : d ≤ min δ 1 := min_le_right _ _
  have hm := pot_mono (bounded_of_law hK c.onK) hp hds z
  have hu := c.lower he hg hp hp.le (hδ.trans (min_le_left _ _))
    (hδ.trans (min_le_right _ _)) z
  linarith

set_option maxHeartbeats 2000000 in
theorem Approx.cut_diff (c : Approx K μ M a R 0)
    (he : 0 < ε) (hg : Guard (log (2*R+1)) ε δ)
    (hr : 0 < r) (hrs : r ≤ s) (hd : s ≤ δ) (hs1 : s ≤ 1) (hsa : s ≤ a)
    (y : ℂ) : pot s μ y - pot r μ y ≤ 2*ε*amp R a := by
  by_cases hnear : ∃ x ∈ K, ‖y-x‖ < s
  · obtain ⟨x,hx,hxy⟩ := hnear
    have hs := hr.trans_le hrs
    have hu := c.upper he hg hs hs.le hd hs1 hsa x hx y hxy
    have hl := c.lower he hg hr hr.le (hrs.trans hd) (hrs.trans hs1) y
    linarith
  push Not at hnear
  have heq : pot s μ y = pot r μ y := by
    apply integral_congr_ae
    filter_upwards [c.onK] with w hw
    have ht := hnear w hw
    rw [cut, cut, max_eq_right ht, max_eq_right (hrs.trans ht)]
  rw [heq, sub_self]
  exact (mul_pos (mul_pos zero_lt_two he) c.pos_amp).le

def envPot (μ : Measure ℂ) (z : ℂ) : ℝ :=
  sInf ((fun r => pot r μ z) '' Ioi 0)

set_option maxHeartbeats 2000000 in
theorem Approx.lo_env (c : Approx K μ M a R 0) (hK : IsCompact K) (z : ℂ) :
    M ≤ envPot μ z := by
  apply le_csInf ((show (Ioi (0 : ℝ)).Nonempty from nonempty_Ioi).image _)
  rintro _ ⟨s,hs,rfl⟩
  exact c.lo_pot hK s hs z

set_option maxHeartbeats 2000000 in
theorem Approx.env_le (c : Approx K μ M a R 0) (hK : IsCompact K)
    (hs : 0 < s) (z : ℂ) : envPot μ z ≤ pot s μ z := by
  refine csInf_le ⟨M,?_⟩ (mem_image_of_mem _ (show s ∈ Ioi (0 : ℝ) from hs))
  rintro _ ⟨r,hr,rfl⟩
  exact c.lo_pot hK r hr z

set_option maxHeartbeats 2000000 in
theorem Approx.eq_env (c : Approx K μ M a R 0) (hK : IsCompact K)
    (ha : 0 < a) (z : ℂ) (hz : z ∈ K) : envPot μ z = M := by
  apply le_antisymm _ (c.lo_env hK z)
  by_contra! h
  let η := (envPot μ z - M) / (2 * amp R a)
  have he : 0 < η := div_pos (sub_pos.mpr h) (mul_pos zero_lt_two c.pos_amp)
  have hid : η * (2*amp R a) = envPot μ z - M :=
    div_mul_cancel₀ _ (mul_pos zero_lt_two c.pos_amp).ne'
  obtain ⟨δ,hd,hg⟩ := log_guard (log (2*R+1)) he
  let d := min a (min δ 1)
  have hp : 0 < d := lt_min ha (lt_min hd zero_lt_one)
  have hδ : d ≤ min δ 1 := min_le_right _ _
  have hu := c.upper he hg hp hp.le (hδ.trans (min_le_left _ _))
    (hδ.trans (min_le_right _ _)) (min_le_left _ _) z hz z (by simpa using hp)
  linarith [c.env_le hK hp z]

set_option maxHeartbeats 2000000 in
theorem Approx.uniform (c : Approx K μ M a R 0) (hK : IsCompact K)
    (ha : 0 < a) : TendstoUniformly (fun h => pot h μ) (envPot μ) (𝓝[>] 0) := by
  let := c.prob
  apply Metric.tendstoUniformly_iff.mpr
  intro τ hτ
  let η := τ/(4 * amp R a)
  have he : 0 < η := div_pos hτ (mul_pos (by norm_num) c.pos_amp)
  have hid : η * (4*amp R a) = τ :=
    div_mul_cancel₀ _ (mul_pos (by norm_num) c.pos_amp).ne'
  obtain ⟨δ,hd,hg⟩ := log_guard (log (2*R+1)) he
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (ge_mem_nhds (lt_min ha (lt_min hd zero_lt_one)))] with s hs hsd
  have hs' : 0 < s := hs
  have hδ := le_min_iff.mp (le_min_iff.mp hsd).2
  intro y
  have hle : pot s μ y - 2*η*amp R a ≤ envPot μ y := by
    apply le_csInf ((show (Ioi (0 : ℝ)).Nonempty from nonempty_Ioi).image _)
    rintro _ ⟨r,hr,rfl⟩
    rcases le_total r s with hrs | hsr
    · linarith [c.cut_diff he hg hr hrs hδ.1 hδ.2 (le_min_iff.mp hsd).1 y]
    · linarith [pot_mono (bounded_of_law hK c.onK) hs' hsr y]
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (c.env_le hK hs' y))]
  linarith

set_option maxHeartbeats 2000000 in
theorem Approx.exact_cert (c : Approx K μ M a R 0) (hK : IsCompact K)
    (ha : 0 < a) : Cert K μ (envPot μ) M := by
  let := c.prob
  have hb := bounded_of_law hK c.onK
  have hu := c.uniform hK ha
  have hf : ∀ᶠ h : ℝ in 𝓝[>] 0, Continuous (pot h μ) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact continuous_pot hb hh
  exact ⟨⟨c.prob,hb,hu,hu.continuous hf.frequently,
    null_of_pot_lower hb (c.lo_pot hK)⟩, c.onK, c.eq_env hK ha, c.lo_env hK⟩

end ECover
end

end
