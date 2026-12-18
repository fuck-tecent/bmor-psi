import Conjectures.BenGreen.OrchardDensity.Proof02D

noncomputable section
section
section
open Set Filter Topology
namespace OMA.Grid652
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def squareGrid : SimpleGraph (ℤ × ℤ) where
  Adj v w := (v.1 = w.1 ∧ |v.2 - w.2| = 1) ∨ (v.2 = w.2 ∧ |v.1 - w.1| = 1)
  symm := ⟨by
    intro v w h
    rcases h with ⟨h,k⟩ | ⟨h,k⟩
    · exact Or.inl ⟨h.symm, (abs_sub_comm _ _).trans k⟩
    · exact Or.inr ⟨h.symm, (abs_sub_comm _ _).trans k⟩⟩
  loopless := ⟨by intro v; simp⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable def snap (p : ℝ × ℝ) : ℤ × ℤ := (⌊p.1⌋, ⌊p.2⌋)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def pixel (p : ℝ × ℝ) : Set (ℤ × ℤ) :=
  {v | |v.1 - (snap p).1| ≤ 1 ∧ |v.2 - (snap p).2| ≤ 1}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def raster (K : Set (ℝ × ℝ)) : Set (ℤ × ℤ) := {v | ∃ p ∈ K, v ∈ pixel p}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma snap_mem (p : ℝ × ℝ) : snap p ∈ pixel p := by simp [pixel]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma floor_close {a b : ℝ} (hab : |a - b| < 1) : |⌊a⌋ - ⌊b⌋| ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hab
  have h₃ := Int.floor_le a
  have h₄ := Int.floor_le b
  have h₅ := Int.lt_floor_add_one a
  have h₆ := Int.lt_floor_add_one b
  have h₇ : (⌊a⌋ : ℝ) < (⌊b⌋ : ℝ) + 2 := by linarith
  have h₈ : (⌊b⌋ : ℝ) < (⌊a⌋ : ℝ) + 2 := by linarith
  have h₉ : ⌊a⌋ < ⌊b⌋ + 2 := by exact_mod_cast h₇
  have h₁₀ : ⌊b⌋ < ⌊a⌋ + 2 := by exact_mod_cast h₈
  rw [abs_le]
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma snap_mem_of_close {p q : ℝ × ℝ} (h : dist q p < 1) : snap q ∈ pixel p := by
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at h
  exact ⟨floor_close h.1, floor_close h.2⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma pixel_reachable {S : Set (ℤ × ℤ)} {p : ℝ × ℝ} (hS : pixel p ⊆ S)
    {v : ℤ × ℤ} (hv : v ∈ pixel p) :
    (squareGrid.induce S).Reachable ⟨snap p, hS (snap_mem p)⟩ ⟨v, hS hv⟩ := by
  obtain ⟨hx,hy⟩ := hv
  let m : ℤ × ℤ := (v.1, (snap p).2)
  have hm : m ∈ pixel p := ⟨hx, by simp [m]⟩
  have h₁ : (squareGrid.induce S).Reachable ⟨snap p, hS (snap_mem p)⟩ ⟨m, hS hm⟩ := by
    by_cases h : v.1 = (snap p).1
    · have he : (⟨snap p, hS (snap_mem p)⟩ : S) = ⟨m, hS hm⟩ :=
        Subtype.ext (Prod.ext h.symm rfl)
      rw [he]
    · apply SimpleGraph.Adj.reachable
      rw [SimpleGraph.induce_adj]
      apply Or.inr
      have hpos := abs_pos.mpr (sub_ne_zero.mpr h)
      exact ⟨rfl, by rw [abs_sub_comm]; change |v.1 - (snap p).1| = 1; omega⟩
  apply h₁.trans
  by_cases h : v.2 = (snap p).2
  · have he : (⟨m, hS hm⟩ : S) = ⟨v, hS ⟨hx,hy⟩⟩ := Subtype.ext (Prod.ext rfl h.symm)
    rw [he]
  · apply SimpleGraph.Adj.reachable
    rw [SimpleGraph.induce_adj]
    apply Or.inl
    have hpos := abs_pos.mpr (sub_ne_zero.mpr h)
    exact ⟨rfl, by rw [abs_sub_comm]; change |v.2 - (snap p).2| = 1; omega⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma raster_preconnected {K : Set (ℝ × ℝ)} (hK : IsPreconnected K) :
    (squareGrid.induce (raster K)).Preconnected := by
  let toVertex (p : K) : raster K := ⟨snap p.val, p.val, p.property, snap_mem _⟩
  have sameComponent (p q : K) (h : dist q.val p.val < 1) :
      (squareGrid.induce (raster K)).Reachable (toVertex p) (toVertex q) :=
    pixel_reachable (S := raster K) (p := p.val) (fun _ hv => ⟨p.val, p.property,hv⟩)
      (snap_mem_of_close h)
  intro a b
  obtain ⟨x,hx,hax⟩ := a.property
  obtain ⟨y,hy,hby⟩ := b.property
  let P (z : K) := (squareGrid.induce (raster K)).Reachable (toVertex ⟨x,hx⟩) (toVertex z)
  have hl : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro z
    filter_upwards [Metric.ball_mem_nhds z (show (0 : ℝ) < 1 by norm_num)] with w hw
    have h := sameComponent z w hw
    exact propext ⟨(·.trans h.symm), (·.trans h)⟩
  let : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp hK
  have hxy : P ⟨y,hy⟩ := (hl.apply_eq_of_preconnectedSpace ⟨y,hy⟩ ⟨x,hx⟩).symm ▸
    SimpleGraph.Reachable.refl _
  exact (pixel_reachable (S := raster K) (p := x) (fun _ hv => ⟨x,hx,hv⟩) hax).symm.trans
    (hxy.trans (pixel_reachable (S := raster K) (p := y) (fun _ hv => ⟨y,hy,hv⟩) hby))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma raster_finite {K : Set (ℝ × ℝ)} (hK : IsCompact K) : (raster K).Finite := by
  obtain ⟨lx,hlx⟩ := (hK.image continuous_fst).bddBelow
  obtain ⟨ly,hly⟩ := (hK.image continuous_snd).bddBelow
  obtain ⟨ux,hux⟩ := (hK.image continuous_fst).bddAbove
  obtain ⟨uy,huy⟩ := (hK.image continuous_snd).bddAbove
  apply (Set.finite_Icc (⌊lx⌋ - 1, ⌊ly⌋ - 1) (⌊ux⌋ + 1, ⌊uy⌋ + 1)).subset
  rintro v ⟨p,hp,hx,hy⟩
  have ax' : ⌊lx⌋ ≤ ⌊p.1⌋ := Int.floor_mono (hlx ⟨p,hp,rfl⟩)
  have ay' : ⌊ly⌋ ≤ ⌊p.2⌋ := Int.floor_mono (hly ⟨p,hp,rfl⟩)
  have bx' : ⌊p.1⌋ ≤ ⌊ux⌋ := Int.floor_mono (hux ⟨p,hp,rfl⟩)
  have by'' : ⌊p.2⌋ ≤ ⌊uy⌋ := Int.floor_mono (huy ⟨p,hp,rfl⟩)
  change |v.1 - ⌊p.1⌋| ≤ 1 at hx
  change |v.2 - ⌊p.2⌋| ≤ 1 at hy
  rw [abs_le] at hx hy
  exact ⟨⟨by dsimp; omega, by dsimp; omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable def scale (h : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1/h, p.2/h)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma scale_continuous (h : ℝ) : Continuous (scale h) :=
  (continuous_fst.div_const h).prodMk (continuous_snd.div_const h)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def rasterAt (h : ℝ) (K : Set (ℝ × ℝ)) := raster (scale h '' K)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma pixel_error {z : ℤ} {p h : ℝ} (hh : 0 < h) (hz : |z - ⌊p/h⌋| ≤ 1) :
    |h * z - p| < 2*h := by
  have h₁ := Int.floor_le (p/h)
  have h₂ := Int.lt_floor_add_one (p/h)
  obtain ⟨hx,hy⟩ := abs_le.mp hz
  have hx' : (-1 : ℝ) ≤ z - (⌊p/h⌋ : ℤ) := by exact_mod_cast hx
  have hy' : (z : ℝ) - (⌊p/h⌋ : ℤ) ≤ 1 := by exact_mod_cast hy
  have h₃ := (le_div_iff₀ hh).mp h₁
  have h₄ := (div_lt_iff₀ hh).mp h₂
  rw [abs_lt]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hx' hh.le,
    mul_le_mul_of_nonneg_right hy' hh.le]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma rasterAt_thickening {z : ℤ × ℤ} {h : ℝ} {K : Set (ℝ × ℝ)}
    (hh : 0 < h) (hz : z ∈ rasterAt h K) :
    (h * z.1, h * z.2) ∈ Metric.thickening (2*h) K := by
  obtain ⟨_,⟨p,hp,rfl⟩,hx,hy⟩ := hz
  apply Metric.mem_thickening_iff.mpr
  refine ⟨p,hp,?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨pixel_error hh hx, pixel_error hh hy⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma eventually_rasterAt_disjoint_iff {K L : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hL : IsCompact L) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), Disjoint (rasterAt h K) (rasterAt h L) ↔ Disjoint K L := by
  by_cases hd : Disjoint K L
  · obtain ⟨r,hr,hsep⟩ := hd.exists_thickenings hK hL.isClosed
    have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < r/2 :=
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by positivity))
    filter_upwards [self_mem_nhdsWithin, hsmall] with h hh hhr
    refine ⟨fun _ => hd,fun _ => Set.disjoint_left.mpr ?_⟩
    intro z hz hw
    have hlt : 2*h ≤ r := by linarith
    exact Set.disjoint_left.mp hsep
      (Metric.thickening_mono hlt _ (rasterAt_thickening hh hz))
      (Metric.thickening_mono hlt _ (rasterAt_thickening hh hw))
  · filter_upwards with h
    refine ⟨fun hgrid => ?_, fun hdis => (hd hdis).elim⟩
    apply Set.disjoint_left.mpr
    intro p hp hq
    exact Set.disjoint_left.mp hgrid
      (show snap (scale h p) ∈ rasterAt h K from ⟨_,⟨p,hp,rfl⟩,snap_mem _⟩)
      (show snap (scale h p) ∈ rasterAt h L from ⟨_,⟨p,hq,rfl⟩,snap_mem _⟩)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem finite_grid_realization {ι : Type*} [Finite ι] (K : ι → Set (ℝ × ℝ))
    (hc : ∀ i, IsCompact (K i)) (hp : ∀ i, IsPreconnected (K i)) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (∀ i, (rasterAt h (K i)).Finite ∧ (squareGrid.induce (rasterAt h (K i))).Preconnected) ∧
      (∀ i j, Disjoint (rasterAt h (K i)) (rasterAt h (K j)) ↔ Disjoint (K i) (K j)) := by
  have pairs : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∀ i j, Disjoint (rasterAt h (K i)) (rasterAt h (K j)) ↔ Disjoint (K i) (K j) := by
    exact Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
      eventually_rasterAt_disjoint_iff (hc i) (hc j)
  filter_upwards [pairs] with h hh
  exact ⟨fun i => ⟨raster_finite ((hc i).image (scale_continuous h)),
    raster_preconnected ((hp i).image _ (scale_continuous h).continuousOn)⟩, hh⟩
open scoped EuclideanGeometry
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def coords (p : (EuclideanSpace ℝ (Fin 2))) : ℝ × ℝ := (p 0, p 1)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma coords_injective : Function.Injective coords := by
  intro p q h
  ext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma coords_continuous : Continuous coords :=
  (PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem plane_grid_realization {ι : Type*} [Finite ι] (K : ι → Set (EuclideanSpace ℝ (Fin 2)))
    (hc : ∀ i, IsCompact (K i)) (hp : ∀ i, IsPreconnected (K i)) :
    ∃ A : ι → Set (ℤ × ℤ),
      (∀ i, (A i).Finite ∧ (squareGrid.induce (A i)).Preconnected) ∧
      (∀ i j, Disjoint (A i) (A j) ↔ Disjoint (K i) (K j)) := by
  obtain ⟨h, h₁, h₂⟩ := (finite_grid_realization (fun i => coords '' K i)
    (fun i => (hc i).image coords_continuous)
    (fun i => (hp i).image _ coords_continuous.continuousOn)).exists
  exact ⟨_,h₁,fun i j => (h₂ i j).trans (Set.disjoint_image_iff coords_injective)⟩
end OMA.Grid652
open scoped BigOperators
namespace OMA.Grid652
variable {W V E J F : Type*}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable def atom (w : W) (u : W) : ℚ := by classical exact if w = u then 1 else 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable def push [Fintype W] (f : W → V) : (W → ℚ) →ₗ[ℚ] (V → ℚ) where
  toFun z := ∑ w, z w • atom (f w)
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a z := by simp [Finset.smul_sum, mul_smul]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma push_atom [Fintype W] (f : W → V) (w : W) : push f (atom w) = atom (f w) := by
  classical
  change (∑ u, (if w = u then (1 : ℚ) else 0) • atom (f u)) = _
  simp [ite_smul]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma push_comp [Fintype W] [Fintype V] {U : Type*} (f : W → V) (g : V → U)
    (z : W → ℚ) : push g (push f z) = push (g ∘ f) z := by
  change push g (∑ w, z w • atom (f w)) = _
  simp only [map_sum, map_smul, push_atom]
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma push_id [Fintype W] (z : W → ℚ) : push id z = z := by
  classical
  ext w
  simp [push, atom]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable def net [Fintype E] (s t : E → V) : (E → ℚ) →ₗ[ℚ] (V → ℚ) :=
  push t - push s
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma net_atom [Fintype E] (s t : E → V) (e : E) : net s t (atom e) = atom (t e) - atom (s e) := by
  simp [net, push_atom]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma net_push [Fintype W] [Fintype E] (s t : E → W) (π : W → V) (z : E → ℚ) :
    push π (net s t z) = net (π ∘ s) (π ∘ t) z := by simp [net, map_sub, push_comp]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma net_sum [Fintype E] [Fintype J] (s t : E ⊕ J → W) (z : E → ℚ) (w : J → ℚ) :
    net s t (Sum.elim z w) =
      net (s ∘ Sum.inl) (t ∘ Sum.inl) z + net (s ∘ Sum.inr) (t ∘ Sum.inr) w := by
  simp [net, push, Fintype.sum_sum_type]
  abel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def ExactDual [Fintype E] (s t : E → V) (l r : E → F) : Prop :=
  ∀ z : E → ℚ, net s t z = 0 ↔ ∃ c : F → ℚ, ∀ e, z e = c (l e) - c (r e)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma atom_sub_mem_range_of_joined [Fintype J] (s t : J → W) {a b : W}
    (h : Relation.EqvGen (fun x y => ∃ j, s j = x ∧ t j = y) a b) :
    atom b - atom a ∈ LinearMap.range (net s t) := by
  induction h with
  | rel a b h =>
    obtain ⟨j,rfl,rfl⟩ := h
    exact ⟨atom j,net_atom s t j⟩
  | refl a => simp
  | symm a b _ ih => simpa using (LinearMap.range (net s t)).neg_mem ih
  | trans a b c _ _ ih₁ ih₂ =>
    convert (LinearMap.range (net s t)).add_mem ih₂ ih₁ using 1
    abel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma mem_internal_range [Fintype J] [Fintype W] [Fintype V] (s t : J → W)
    (π : W → V) (anchor : V → W)
    (joined : ∀ w, Relation.EqvGen (fun x y => ∃ j, s j = x ∧ t j = y) (anchor (π w)) w)
    {b : W → ℚ} (hb : push π b = 0) :
    b ∈ LinearMap.range (net s t) := by
  have h₁ : (∑ w, b w • (atom w - atom (anchor (π w)))) ∈ LinearMap.range (net s t) :=
    Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ (atom_sub_mem_range_of_joined s t (joined w))
  have h₂ : push (anchor ∘ π) b = 0 := by rw [← push_comp, hb, map_zero]
  simp only [smul_sub, Finset.sum_sub_distrib] at h₁
  change push id b - push (anchor ∘ π) b ∈ _ at h₁
  simpa [push_id, h₂] using h₁
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem exactDual_contract [Fintype E] [Fintype J] [Fintype W] [Fintype V]
    (s t : E ⊕ J → W) (l r : E ⊕ J → F) (hD : ExactDual s t l r)
    (π : W → V) (anchor : V → W) (internal : ∀ j : J, π (s (.inr j)) = π (t (.inr j)))
    (joined : ∀ w, Relation.EqvGen
      (fun x y => ∃ j : J, s (.inr j) = x ∧ t (.inr j) = y) (anchor (π w)) w) :
    ExactDual (π ∘ s ∘ Sum.inl) (π ∘ t ∘ Sum.inl) (l ∘ Sum.inl) (r ∘ Sum.inl) := by
  have collapsed (w : J → ℚ) : push π (net (s ∘ Sum.inr) (t ∘ Sum.inr) w) = 0 := by
    rw [net_push]
    have heq : π ∘ s ∘ Sum.inr = π ∘ t ∘ Sum.inr := funext internal
    simp [heq, net]
  intro z
  constructor
  · intro hz
    obtain ⟨w,hw⟩ := mem_internal_range (s ∘ Sum.inr) (t ∘ Sum.inr) π anchor joined
      (b := -net (s ∘ Sum.inl) (t ∘ Sum.inl) z) (by rw [map_neg, net_push, hz, neg_zero])
    have hfull : net s t (Sum.elim z w) = 0 := by rw [net_sum, hw, add_neg_cancel]
    obtain ⟨c,hc⟩ := (hD _).mp hfull
    exact ⟨c,fun e => hc (.inl e)⟩
  · rintro ⟨c,hc⟩
    let w (j : J) := c (l (.inr j)) - c (r (.inr j))
    have hfull : net s t (Sum.elim z w) = 0 :=
      (hD _).mpr ⟨c,fun e => by cases e with | inl e => exact hc e | inr j => rfl⟩
    have hh := congrArg (push π) hfull
    simpa only [net_sum, map_add, collapsed, add_zero, net_push, map_zero] using hh
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev GridPoint := ℤ × ℤ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev GridEdge := GridPoint ⊕ GridPoint
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def gridHead : GridEdge → GridPoint := Sum.elim id id
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def gridTail : GridEdge → GridPoint :=
  Sum.elim (fun p => (p.1-1,p.2)) (fun p => (p.1,p.2-1))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def faceLeft : GridEdge → GridPoint :=
  Sum.elim id (fun p => (p.1+1,p.2))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def faceRight : GridEdge → GridPoint :=
  Sum.elim (fun p => (p.1,p.2+1)) id
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def primitive (f : ℤ → ℚ) (x : ℤ) : ℚ :=
  x.inductionOn' 0 0 (fun i _ a => a + f i) (fun i _ a => a - f (i-1))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma primitive_zero (f : ℤ → ℚ) : primitive f 0 = 0 := Int.inductionOn'_self
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma primitive_succ (f : ℤ → ℚ) (x : ℤ) : primitive f (x+1) = primitive f x + f x := by
  by_cases hx : 0 ≤ x
  · exact Int.inductionOn'_add_one hx
  · have he : primitive f (x+1-1) = primitive f (x+1) - f (x+1-1) :=
      Int.inductionOn'_sub_one (by omega : x+1 ≤ (0:ℤ))
    simp only [add_sub_cancel_right] at he
    linarith
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma grid_integral (H V : ℤ → ℤ → ℚ)
    (hdiv : ∀ i j, H (i+1) j + V i (j+1) = H i j + V i j) :
    ∃ c : GridPoint → ℚ, (∀ i j, H i j = c (i,j) - c (i,j+1)) ∧
      (∀ i j, V i j = c (i+1,j) - c (i,j)) := by
  let c (p : GridPoint) := primitive (fun i => V i p.2) p.1 - primitive (H 0) p.2
  have hv (i j : ℤ) : c (i+1,j) = c (i,j) + V i j := by simp [c, primitive_succ]; ring
  refine ⟨c,?_,fun i j => by rw [hv]; ring⟩
  intro i j
  have step (i : ℤ) :
      (H i j = c (i,j) - c (i,j+1)) ↔ (H (i+1) j = c (i+1,j) - c (i+1,j+1)) := by
    rw [hv, hv]
    constructor <;> intro hh <;> linarith [hdiv i j]
  refine Int.inductionOn' i 0 ?_ (fun n _ => (step n).mp) ?_
  · simp [c,primitive_zero,primitive_succ]
  · intro n _ ih
    apply (step (n-1)).mpr
    simpa using ih
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma push_inj_apply [Fintype E] (f : E → W) (hf : Function.Injective f) (z : E → ℚ) (e : E) :
    push f z (f e) = z e := by
  classical
  simp [push, atom, hf.eq_iff, mul_ite]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma push_outside [Fintype E] (f : E → W) (z : E → ℚ) (w : W) (hw : w ∉ Set.range f) :
    push f z w = 0 := by
  classical
  have hn : ∀ e, f e ≠ w := fun e he => hw ⟨e,he⟩
  simp [push,atom,hn]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma head_atom (e : GridEdge) (i j : ℤ) :
    atom (gridHead e) (i,j) = atom e (.inl (i,j)) + atom e (.inr (i,j)) := by
  classical
  cases e with
  | inl p => by_cases h : p = (i,j) <;> simp [gridHead,atom,h]
  | inr p => by_cases h : p = (i,j) <;> simp [gridHead,atom,h]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma tail_atom (e : GridEdge) (i j : ℤ) :
    atom (gridTail e) (i,j) = atom e (.inl (i+1,j)) + atom e (.inr (i,j+1)) := by
  classical
  rcases e with ⟨x,y⟩ | ⟨x,y⟩ <;> simp [gridTail,atom,Prod.mk.injEq,sub_eq_iff_eq_add]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma grid_net_apply [Fintype E] (key : E → GridEdge) (z : E → ℚ) (i j : ℤ) :
    net (gridTail ∘ key) (gridHead ∘ key) z (i,j) =
      (push key z (.inl (i,j)) + push key z (.inr (i,j))) -
      (push key z (.inl (i+1,j)) + push key z (.inr (i,j+1))) := by
  classical
  simp [net, push, head_atom, tail_atom, mul_add, Finset.sum_add_distrib]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def missing (key : E → GridEdge) (a b : GridPoint) : Prop :=
  ∃ d ∉ Set.range key, faceLeft d = a ∧ faceRight d = b
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem grid_exactDual [Fintype E] (key : E → GridEdge) (inj : Function.Injective key) :
    ExactDual (gridTail ∘ key) (gridHead ∘ key)
      (Quot.mk (missing key) ∘ faceLeft ∘ key) (Quot.mk (missing key) ∘ faceRight ∘ key) := by
  classical
  intro z
  let H (i j : ℤ) := push key z (.inl (i,j))
  let V (i j : ℤ) := push key z (.inr (i,j))
  have diviff : net (gridTail ∘ key) (gridHead ∘ key) z = 0 ↔
      ∀ i j, H (i+1) j + V i (j+1) = H i j + V i j := by
    constructor
    · intro hz i j
      have he := congrFun hz (i,j)
      rw [grid_net_apply] at he
      exact (sub_eq_zero.mp he).symm
    · intro he
      funext ⟨i,j⟩
      exact (grid_net_apply key z i j).trans (sub_eq_zero.mpr (he i j).symm)
  rw [diviff]
  constructor
  · intro hdiv
    obtain ⟨c,hH,hV⟩ := grid_integral H V hdiv
    have hgrad (e : GridEdge) : push key z e = c (faceLeft e) - c (faceRight e) := by
      rcases e with ⟨i,j⟩ | ⟨i,j⟩
      · exact hH i j
      · exact hV i j
    have compat : ∀ a b, missing key a b → c a = c b := by
      rintro _ _ ⟨e,he,rfl,rfl⟩
      exact sub_eq_zero.mp ((hgrad e).symm.trans (push_outside key z e he))
    exact ⟨Quot.lift c compat,fun e => (push_inj_apply key inj z e).symm.trans (hgrad (key e))⟩
  · rintro ⟨c,hc⟩
    let q := Quot.mk (missing key)
    have he (d : GridEdge) : push key z d = c (q (faceLeft d)) - c (q (faceRight d)) := by
      by_cases hd : d ∈ Set.range key
      · obtain ⟨e,rfl⟩ := hd
        exact (push_inj_apply key inj z e).trans (hc e)
      · have hq : q (faceLeft d) = q (faceRight d) := Quot.sound ⟨d,hd,rfl,rfl⟩
        simp [hq, push_outside key z d hd]
    intro i j
    dsimp only [H,V]
    rw [he,he,he,he]
    simp [faceLeft,faceRight]
end OMA.Grid652
open Set Matrix Module
open scoped BigOperators
namespace OMA.Grid652
variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
variable {k : Type*} [Field k]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
omit [Fintype V] in
lemma circulation_support_card [DecidableEq k] (edge : E → Finset V)
    (two : ∀ e, (edge e).card = 2) (simple : Function.Injective edge)
    (M : Matrix V E k) (suppM : ∀ v e, M v e ≠ 0 ↔ v ∈ edge e)
    {z : E → k} (hne : z ≠ 0) (hcycle : M.mulVec z = 0) :
    3 ≤ (Finset.univ.filter fun e => z e ≠ 0).card := by
  classical
  let S := Finset.univ.filter fun e => z e ≠ 0
  have hs {e : E} : e ∈ S ↔ z e ≠ 0 := by simp [S]
  have another {e : E} (he : e ∈ S) {v : V} (hv : v ∈ edge e) :
      ∃ f ∈ S.erase e, v ∈ edge f := by
    by_contra! no
    have eq : (M.mulVec z) v = M v e * z e := by
      apply Finset.sum_eq_single e
      · intro f _ hfe
        by_cases hf : f ∈ S
        · have hvf := no f (Finset.mem_erase.mpr ⟨hfe,hf⟩)
          have hM : M v f = 0 := not_ne_iff.mp (fun hp => hvf ((suppM v f).mp hp))
          simp [hM]
        · have hz : z f = 0 := by simpa [S] using hf
          simp [hz]
      · simp
    have hzero : (M.mulVec z) v = 0 := congrFun hcycle v
    exact (mul_ne_zero ((suppM v e).mpr hv) (hs.mp he)) (eq.symm.trans hzero)
  by_contra! hcard
  have hz : ∃ e, z e ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨e,he⟩ := hz
  have hem := hs.mpr he
  have hone : (S.erase e).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hem]
    change S.card < 3 at hcard
    omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by rw [two]; decide : 0 < (edge e).card)
  obtain ⟨f,hf,_⟩ := another hem hv
  have sub : edge e ⊆ edge f := by
    intro w hw
    obtain ⟨g,hg,hwg⟩ := another hem hw
    exact (Finset.card_le_one.mp hone g hg f hf) ▸ hwg
  have heq : e = f := simple (Finset.eq_of_subset_of_card_le sub (by rw [two,two]))
  exact (Finset.mem_erase.mp hf).1 heq.symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable def faceBoundary (l r : E → F) (f : F) (e : E) : k := by
  classical exact (if l e = f then 1 else 0) - (if r e = f then 1 else 0)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem euler_of_face_potentials (edge : E → Finset V) (two : ∀ e, (edge e).card = 2)
    (simple : Function.Injective edge) (M : Matrix V E k) (suppM : ∀ v e, M v e ≠ 0 ↔ v ∈ edge e)
    (l r : E → F) (hface : ∀ f, M.mulVec (faceBoundary l r f) = 0)
    (hfill : ∀ z : E → k, M.mulVec z = 0 → ∃ c : F → k, ∀ e, z e = c (l e) - c (r e)) :
    Fintype.card E ≤ 3 * Fintype.card V := by
  classical
  let B := faceBoundary (k := k) l r
  let A : Finset F := Finset.univ.filter fun f => B f ≠ 0
  have doubleCount : A.card • (3 : ℕ) ≤ (Finset.univ : Finset E).card • 2 := by
    apply Finset.card_nsmul_le_card_nsmul (fun f e => B f e ≠ 0)
    · intro f hf
      exact circulation_support_card edge two simple M suppM
        (Finset.mem_filter.mp hf).2 (hface f)
    · intro e _
      apply le_trans (Finset.card_le_card (t := {l e,r e}) ?_) Finset.card_le_two
      intro f hf
      by_contra! hn
      have hz := (Finset.mem_filter.mp hf).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact hz (by simp [B, faceBoundary, Ne.symm hn.1, Ne.symm hn.2])
  let column (f : A) := B f.val
  have hspan : LinearMap.ker M.mulVecLin ≤ Submodule.span k (Set.range column) := by
    intro z hz
    obtain ⟨c,hc⟩ := hfill z (by exact hz)
    have hcomb : z = ∑ f : F, c f • B f := by
      ext e
      rw [hc]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, B, faceBoundary,
        mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
      simp
    rw [hcomb]
    apply Submodule.sum_mem
    intro f _
    by_cases hf : f ∈ A
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨f,hf⟩,rfl⟩)
    · have hzero : B f = 0 := by simpa [A] using hf
      simp [hzero]
  have hker := (Submodule.finrank_mono hspan).trans (finrank_range_le_card (R := k) column)
  have hrange := (LinearMap.range M.mulVecLin).finrank_le
  have htotal := M.mulVecLin.finrank_range_add_finrank_ker
  simp only [finrank_pi, Fintype.card_coe] at hker hrange htotal
  have hcount : A.card * 3 ≤ Fintype.card E * 2 := by simpa using doubleCount
  omega
end OMA.Grid652
open Set Matrix Module
namespace OMA.Grid652
variable {W V E J F : Type*}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma exactDual_bound [DecidableEq V] [Fintype V] [Fintype E] (s t : E → V)
    (different : ∀ e, s e ≠ t e)
    (simple : Function.Injective (fun e => ({s e,t e} : Finset V)))
    (l r : E → F) (hD : ExactDual s t l r) :
    Fintype.card E ≤ 3 * Fintype.card V := by
  classical
  let D := Finset.univ.image l ∪ Finset.univ.image r
  let L (e : E) : D := ⟨l e,Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  let R (e : E) : D := ⟨r e,Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  let M (v : V) (e : E) := atom (t e) v - atom (s e) v
  have eq (z : E → ℚ) : Matrix.mulVec M z = net s t z := by
    ext v
    simp [Matrix.mulVec,dotProduct,M,net,push,mul_comm,mul_sub,Finset.sum_sub_distrib]
  apply euler_of_face_potentials (fun e => ({s e,t e} : Finset V)) (fun e => by simp [different e])
    simple M _ L R
  · intro f
    rw [eq]
    apply (hD _).mpr
    refine ⟨fun p => atom p f.val,fun e => ?_⟩
    simp only [faceBoundary,atom]
    have h₁ : (L e = f) ↔ l e = f.val := Subtype.ext_iff
    have h₂ : (R e = f) ↔ r e = f.val := Subtype.ext_iff
    simp [h₁,h₂]
  · intro z hz
    obtain ⟨c,hc⟩ := (hD _).mp ((eq z).symm.trans hz)
    exact ⟨fun p => c p.val,hc⟩
  · intro v e
    by_cases h : s e = v
    · subst v
      simp [M,atom,(different e).symm]
    · by_cases h' : t e = v
      · subst v
        simp [M,atom,h]
      · simp [M,atom,h,h',Ne.symm h,Ne.symm h']
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma injective_net [Fintype E] [Fintype W] (s t : E → W) (p : W → V)
    (hp : Function.Injective p) (z : E → ℚ) :
    net (p ∘ s) (p ∘ t) z = 0 ↔ net s t z = 0 := by
  rw [← net_push]
  refine ⟨fun h => funext fun w => ?_,fun h => by simp [h]⟩
  exact (push_inj_apply p hp _ w).symm.trans (congrFun h (p w))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem euler_grid_minor [DecidableEq V] [Fintype E] [Fintype J] [Fintype W] [Fintype V]
    (s t : E ⊕ J → W) (p : W → GridPoint) (hp : Function.Injective p)
    (key : E ⊕ J → GridEdge) (inj : Function.Injective key)
    (tail : gridTail ∘ key = p ∘ s) (head : gridHead ∘ key = p ∘ t)
    (π : W → V) (anchor : V → W)
    (internal : ∀ j : J, π (s (.inr j)) = π (t (.inr j)))
    (joined : ∀ w, Relation.EqvGen
      (fun x y => ∃ j : J, s (.inr j) = x ∧ t (.inr j) = y) (anchor (π w)) w)
    (different : ∀ e : E, π (s (.inl e)) ≠ π (t (.inl e)))
    (simple : Function.Injective (fun e : E => ({π (s (.inl e)),π (t (.inl e))} : Finset V))) :
    Fintype.card E ≤ 3 * Fintype.card V := by
  let l := Quot.mk (missing key) ∘ faceLeft ∘ key
  let r := Quot.mk (missing key) ∘ faceRight ∘ key
  have hD : ExactDual s t l r := by
    intro z
    have hD := grid_exactDual key inj z
    rw [tail,head,injective_net s t p hp] at hD
    exact hD
  exact exactDual_bound _ _ different simple _ _ (exactDual_contract s t l r hD π anchor internal joined)
end OMA.Grid652
open Set
namespace OMA.Grid652
variable {X V E : Type*}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma before_target (G : SimpleGraph X) {C T : Set X} {a b : C}
    (p : (G.induce C).Walk a b) (ha : a.val ∉ T) (hb : b.val ∈ T) :
    ∃ D : Set X, D ⊆ C ∧ a.val ∈ D ∧ Disjoint D T ∧ (G.induce D).Preconnected ∧
      ∃ x ∈ D, ∃ y ∈ T, G.Adj x y := by
  classical
  induction p with
  | nil => exact (ha hb).elim
  | @cons a u b au p ih =>
    by_cases hu : u.val ∈ T
    · refine ⟨{a.val},Set.singleton_subset_iff.mpr a.property,rfl,?_,?_,a.val,rfl,u.val,hu,au⟩
      · simpa using ha
      · intro x y
        have he : x = y := Subtype.ext (x.property.trans y.property.symm)
        rw [he]
    · obtain ⟨D,hDC,huD,hd,hc,tail⟩ := ih hu hb
      let S : Set X := {a.val,u.val}
      have aS : a.val ∈ S := by simp [S]
      have uS : u.val ∈ S := by simp [S]
      refine ⟨S ∪ D,Set.union_subset ?_ hDC, Or.inl aS,disjoint_union_left.mpr ⟨?_,hd⟩,?_,?_⟩
      · intro x hx
        rcases hx with rfl | h
        · exact a.property
        · exact h ▸ u.property
      · intro I hS hT x hx
        rcases hS hx with he | he
        · exact ha (he ▸ hT hx)
        · exact hu (he ▸ hT hx)
      · exact (G.induce_union_connected (G.induce_pair_connected_of_adj au).preconnected hc
          ⟨u.val,uS,huD⟩).preconnected
      · obtain ⟨x,hx,y,hy,hxy⟩ := tail
        exact ⟨x,Or.inr hx,y,hy,hxy⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma patches_reach {G : SimpleGraph X} {A B : Set X} (h : A ⊆ B)
    {x y : A} (p : (G.induce A).Reachable x y) :
    (G.induce B).Reachable ⟨x.val,h x.property⟩ ⟨y.val,h y.property⟩ := by
  exact p.map (⟨Set.inclusion h,fun {a b} ha => ha⟩ : G.induce A →g G.induce B)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem shrink_connectors [Finite E] (G : SimpleGraph X) (s t : E → V)
    (hne : ∀ e, s e ≠ t e) (B : V → Set X) (C : E → Set X)
    (Bfin : ∀ v, (B v).Finite) (Cfin : ∀ e, (C e).Finite)
    (Bne : ∀ v, (B v).Nonempty) (Bconn : ∀ v, (G.induce (B v)).Preconnected)
    (Cconn : ∀ e, (G.induce (C e)).Preconnected)
    (BB : ∀ v w, v ≠ w → Disjoint (B v) (B w)) (CC : ∀ e f, e ≠ f → Disjoint (C e) (C f))
    (touch : ∀ e v, ¬Disjoint (C e) (B v) ↔ s e = v ∨ t e = v) :
    ∃ R : V → Set X, (∀ v, (R v).Finite ∧ (R v).Nonempty ∧ (G.induce (R v)).Preconnected) ∧
      (∀ v w, v ≠ w → Disjoint (R v) (R w)) ∧
      ∀ e, ∃ x ∈ R (s e), ∃ y ∈ R (t e), G.Adj x y := by
  classical
  have expandBranch (e : E) : ∃ D : Set X, D ⊆ C e ∧ (D ∩ B (s e)).Nonempty ∧
      Disjoint D (B (t e)) ∧ (G.induce D).Preconnected ∧ ∃ x ∈ D, ∃ y ∈ B (t e), G.Adj x y := by
    obtain ⟨x,hx,hxs⟩ := Set.not_disjoint_iff.mp ((touch e (s e)).mpr (Or.inl rfl))
    obtain ⟨y,hy,hyt⟩ := Set.not_disjoint_iff.mp ((touch e (t e)).mpr (Or.inr rfl))
    have hxt := Set.disjoint_left.mp (BB _ _ (hne e)) hxs
    obtain ⟨p⟩ := Cconn e ⟨x,hx⟩ ⟨y,hy⟩
    obtain ⟨D,hDC,hxD,hdt,hD,htouch⟩ := before_target G p hxt hyt
    exact ⟨D,hDC,⟨x,hxD,hxs⟩,hdt,hD,htouch⟩
  choose D sub inter avoid conn bridge using expandBranch
  let R (v : V) := B v ∪ ⋃ e : {e // s e = v}, D e.val
  have Bsub (v : V) : B v ⊆ R v := Set.subset_union_left
  have Dsub (e : E) : D e ⊆ R (s e) := fun x hx => Or.inr (Set.mem_iUnion.mpr ⟨⟨e,rfl⟩,hx⟩)
  have avoid' (e : E) (v : V) (h : s e ≠ v) : Disjoint (D e) (B v) := by
    by_cases ht : t e = v
    · exact ht ▸ avoid e
    · apply Disjoint.mono_left (sub e)
      by_contra! hh
      exact ((touch e v).mp hh).elim h ht
  refine ⟨R,?_,?_,?_⟩
  · intro v
    refine ⟨(Bfin v).union (Set.finite_iUnion fun e => (Cfin e.val).subset (sub e.val)),
      (Bne v).mono (Bsub v),?_⟩
    obtain ⟨a,ha⟩ := Bne v
    have reaches (p : R v) : (G.induce (R v)).Reachable ⟨a,Bsub v ha⟩ p := by
      rcases p with ⟨p,hp | hp⟩
      · exact patches_reach (Bsub v) (Bconn v ⟨a,ha⟩ ⟨p,hp⟩)
      · obtain ⟨⟨e,rfl⟩,he⟩ := Set.mem_iUnion.mp hp
        obtain ⟨d,hd,hb⟩ := inter e
        exact (patches_reach (Bsub _) (Bconn _ ⟨a,ha⟩ ⟨d,hb⟩)).trans
          (patches_reach (Dsub e) (conn e ⟨d,hd⟩ ⟨p,he⟩))
    exact fun p q => (reaches p).symm.trans (reaches q)
  · intro v w hvw
    apply Set.disjoint_left.mpr
    rintro x (hx | hx) (hy | hy)
    · exact Set.disjoint_left.mp (BB _ _ hvw) hx hy
    · obtain ⟨⟨e,he⟩,hy'⟩ := Set.mem_iUnion.mp hy
      exact Set.disjoint_left.mp (avoid' e v (he ▸ hvw.symm)) hy' hx
    · obtain ⟨⟨e,he⟩,hx'⟩ := Set.mem_iUnion.mp hx
      exact Set.disjoint_left.mp (avoid' e w (he ▸ hvw)) hx' hy
    · obtain ⟨⟨e,he⟩,hx'⟩ := Set.mem_iUnion.mp hx
      obtain ⟨⟨f,hf⟩,hy'⟩ := Set.mem_iUnion.mp hy
      have hef : e ≠ f := fun h => hvw (he.symm.trans ((congrArg s h).trans hf))
      exact Set.disjoint_left.mp (CC _ _ hef) (sub _ hx') (sub _ hy')
  · intro e
    obtain ⟨x,hx,y,hy,h⟩ := bridge e
    exact ⟨x,Dsub e hx,y,Bsub _ hy,h⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma grid_arrow {x y : GridPoint} (h : squareGrid.Adj x y) :
    (∃ d, gridTail d = x ∧ gridHead d = y) ∨ (∃ d, gridTail d = y ∧ gridHead d = x) := by
  obtain ⟨i,j⟩ := x
  obtain ⟨k,m⟩ := y
  rcases h with ⟨h,hd⟩ | ⟨h,hd⟩
  · change i = k at h
    subst k
    change |j - m| = 1 at hd
    rcases abs_choice (j-m) with hab | hab
    · exact Or.inr ⟨.inr (i,j),Prod.ext rfl (by dsimp [gridTail]; omega),rfl⟩
    · exact Or.inl ⟨.inr (i,m),Prod.ext rfl (by dsimp [gridTail]; omega),rfl⟩
  · change j = m at h
    subst m
    change |i - k| = 1 at hd
    rcases abs_choice (i-k) with hab | hab
    · exact Or.inr ⟨.inl (i,j),Prod.ext (by dsimp [gridTail]; omega) rfl,rfl⟩
    · exact Or.inl ⟨.inl (k,j),Prod.ext (by dsimp [gridTail]; omega) rfl,rfl⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem grid_branch_bound [DecidableEq V] [Fintype V] [Fintype E] (s t : E → V)
    (hne : ∀ e, s e ≠ t e) (simple : Function.Injective (fun e => ({s e,t e} : Finset V)))
    (R : V → Set GridPoint)
    (Rprop : ∀ v, (R v).Finite ∧ (R v).Nonempty ∧ (squareGrid.induce (R v)).Preconnected)
    (Rdis : ∀ v w, v ≠ w → Disjoint (R v) (R w))
    (bridge : ∀ e, ∃ x ∈ R (s e), ∃ y ∈ R (t e), squareGrid.Adj x y) :
    Fintype.card E ≤ 3 * Fintype.card V := by
  classical
  let (v : V) : Fintype (R v) := (Rprop v).1.fintype
  let W := (v : V) × R v
  let pos (w : W) : GridPoint := w.2.val
  have posinj : Function.Injective pos := by
    rintro ⟨v,x⟩ ⟨w,y⟩ he
    have hvw : v = w := by
      by_contra h
      exact Set.disjoint_left.mp (Rdis _ _ h) x.property ((show x.val = y.val from he) ▸ y.property)
    subst w
    exact congrArg (Sigma.mk v) (Subtype.ext he)
  have chooseBridge (e : E) : ∃ (a b : W) (d : GridEdge),
      (a.1 = s e ∧ b.1 = t e ∨ a.1 = t e ∧ b.1 = s e) ∧
      gridTail d = pos a ∧ gridHead d = pos b := by
    obtain ⟨x,hx,y,hy,hxy⟩ := bridge e
    rcases grid_arrow hxy with ⟨d,hd1,hd2⟩ | ⟨d,hd1,hd2⟩
    · exact ⟨⟨_,x,hx⟩,⟨_,y,hy⟩,d,Or.inl ⟨rfl,rfl⟩,hd1,hd2⟩
    · exact ⟨⟨_,y,hy⟩,⟨_,x,hx⟩,d,Or.inr ⟨rfl,rfl⟩,hd1,hd2⟩
  choose a b d owners tail head using chooseBridge
  have pairEq (e : E) : ({(a e).1,(b e).1} : Finset V) = {s e,t e} := by
    rcases owners e with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · simp [ha,hb]
    · rw [ha,hb,Finset.pair_comm]
  have distinct (e : E) : (a e).1 ≠ (b e).1 := by
    rcases owners e with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · simpa [ha,hb] using hne e
    · simpa [ha,hb] using (hne e).symm
  let J := {p : W × W // p.1.1 = p.2.1 ∧ ∃ k, gridTail k = pos p.1 ∧ gridHead k = pos p.2}
  have hJ (j : J) := j.property.2
  choose d' jt jh using hJ
  let src : E ⊕ J → W := Sum.elim a (fun j => j.val.1)
  let dst : E ⊕ J → W := Sum.elim b (fun j => j.val.2)
  let key : E ⊕ J → GridEdge := Sum.elim d d'
  have T (k : E ⊕ J) : gridTail (key k) = pos (src k) := by
    rcases k with e | j
    · exact tail e
    · exact jt j
  have H (k : E ⊕ J) : gridHead (key k) = pos (dst k) := by
    rcases k with e | j
    · exact head e
    · exact jh j
  have inj : Function.Injective key := by
    intro k k' he
    have hs := posinj ((T k).symm.trans ((congrArg gridTail he).trans (T k')))
    have ht := posinj ((H k).symm.trans ((congrArg gridHead he).trans (H k')))
    rcases k with e | j <;> rcases k' with f | i
    · apply congrArg Sum.inl
      apply simple
      exact (pairEq e).symm.trans ((congrArg₂ (fun x y : W => ({x.1,y.1} : Finset V)) hs ht).trans
        (pairEq f))
    · exfalso
      exact distinct e ((congrArg Sigma.fst hs).trans (i.property.1.trans (congrArg Sigma.fst ht).symm))
    · exfalso
      exact distinct f ((congrArg Sigma.fst hs).symm.trans (j.property.1.trans (congrArg Sigma.fst ht)))
    · exact congrArg Sum.inr (Subtype.ext (Prod.ext hs ht))
  let anchor (v : V) : W := ⟨v, Classical.choose (Rprop v).2.1, Classical.choose_spec (Rprop v).2.1⟩
  let rel (x y : W) := ∃ j : J, src (.inr j) = x ∧ dst (.inr j) = y
  have step {v : V} {x y : R v} (adj : (squareGrid.induce (R v)).Adj x y) :
      Relation.EqvGen rel (⟨v,x⟩ : W) ⟨v,y⟩ := by
    rcases grid_arrow adj with h | h
    · exact .rel _ _ ⟨⟨(⟨v,x⟩,⟨v,y⟩),rfl,h⟩,rfl,rfl⟩
    · exact .symm _ _ (.rel _ _ ⟨⟨(⟨v,y⟩,⟨v,x⟩),rfl,h⟩,rfl,rfl⟩)
  have joins {v : V} {x y : R v} (p : (squareGrid.induce (R v)).Walk x y) :
      Relation.EqvGen rel (⟨v,x⟩ : W) ⟨v,y⟩ := by
    induction p with
    | nil => exact .refl _
    | cons adj _ ih => exact .trans _ _ _ (step adj) ih
  apply euler_grid_minor src dst pos posinj key inj (funext T) (funext H) Sigma.fst anchor
    (fun j => j.property.1) _ distinct
  · intro e f he
    exact simple ((pairEq e).symm.trans (he.trans (pairEq f)))
  · rintro ⟨v,w⟩
    obtain ⟨p⟩ := (Rprop v).2.2 (anchor v).2 w
    exact joins p
open scoped EuclideanGeometry
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem grid_patch_bound [DecidableEq V] [Fintype V] [Fintype E] (s t : E → V)
    (hne : ∀ e, s e ≠ t e) (simple : Function.Injective (fun e => ({s e,t e} : Finset V)))
    (B : V → Set (EuclideanSpace ℝ (Fin 2))) (C : E → Set (EuclideanSpace ℝ (Fin 2)))
    (Bprop : ∀ v, (B v).Nonempty ∧ IsCompact (B v) ∧ IsPreconnected (B v))
    (Cprop : ∀ e, IsCompact (C e) ∧ IsPreconnected (C e))
    (BB : ∀ v w, v ≠ w → Disjoint (B v) (B w)) (CC : ∀ e f, e ≠ f → Disjoint (C e) (C f))
    (touch : ∀ e v, ¬Disjoint (C e) (B v) ↔ s e = v ∨ t e = v) :
    Fintype.card E ≤ 3 * Fintype.card V := by
  let K : V ⊕ E → Set (EuclideanSpace ℝ (Fin 2)) := Sum.elim B C
  obtain ⟨A,info,dis⟩ := plane_grid_realization K
    (fun i => by cases i with | inl v => exact (Bprop v).2.1 | inr e => exact (Cprop e).1)
    (fun i => by cases i with | inl v => exact (Bprop v).2.2 | inr e => exact (Cprop e).2)
  have nonempty (v : V) : (A (.inl v)).Nonempty := by
    by_contra! hn
    have hD := (dis (.inl v) (.inl v)).mp (by simp [hn])
    exact (Bprop v).1.ne_empty (disjoint_self.mp hD)
  obtain ⟨R,hR,hdis,hbridge⟩ := shrink_connectors squareGrid s t hne (A ∘ Sum.inl) (A ∘ Sum.inr)
    (fun v => (info (.inl v)).1) (fun e => (info (.inr e)).1) nonempty
    (fun v => (info (.inl v)).2) (fun e => (info (.inr e)).2)
    (fun v w h => (dis _ _).mpr (BB v w h)) (fun e f h => (dis _ _).mpr (CC e f h))
    (fun e v => (not_congr (dis (.inr e) (.inl v))).trans (touch e v))
  exact grid_branch_bound s t hne simple R hR hdis hbridge
end OMA.Grid652
namespace OMA.Grid652
open Set
open scoped EuclideanGeometry Classical
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable def loCut : unitInterval := ⟨1/3, by constructor <;> norm_num⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable def hiCut : unitInterval := ⟨2/3, by constructor <;> norm_num⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma cuts : (0 : unitInterval) < loCut ∧ loCut < hiCut ∧ hiCut < 1 := by
  change (0:ℝ) < 1/3 ∧ (1:ℝ)/3 < 2/3 ∧ (2:ℝ)/3 < 1
  norm_num
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure DrawArc (Q : Finset (EuclideanSpace ℝ (Fin 2))) where
  src : Q
  dst : Q
  path : Path (src : (EuclideanSpace ℝ (Fin 2))) (dst : (EuclideanSpace ℝ (Fin 2)))
  inj : Function.Injective path
  vertex : ∀ (v : Q), (v : (EuclideanSpace ℝ (Fin 2))) ∈ range path → v = src ∨ v = dst
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def DrawArc.tip {Q} (d : DrawArc Q) : Bool → Q
  | false => d.src
  | true => d.dst
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def outerTimes : Bool → Set unitInterval
  | false => Icc 0 loCut
  | true => Icc hiCut 1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def DrawArc.outer {Q} (d : DrawArc Q) (b : Bool) : Set (EuclideanSpace ℝ (Fin 2)) :=
  d.path '' outerTimes b
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def DrawArc.middle {Q} (d : DrawArc Q) : Set (EuclideanSpace ℝ (Fin 2)) :=
  d.path '' Icc loCut hiCut
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma DrawArc.outer_props {Q} (d : DrawArc Q) (b : Bool) :
    (d.tip b : (EuclideanSpace ℝ (Fin 2))) ∈ d.outer b ∧ IsCompact (d.outer b) ∧ IsPreconnected (d.outer b) := by
  cases b
  · exact ⟨⟨0, ⟨le_rfl, cuts.1.le⟩, d.path.source⟩, isCompact_Icc.image d.path.continuous,
      isPreconnected_Icc.image _ d.path.continuous.continuousOn⟩
  · exact ⟨⟨1, ⟨cuts.2.2.le, le_rfl⟩, d.path.target⟩, isCompact_Icc.image d.path.continuous,
      isPreconnected_Icc.image _ d.path.continuous.continuousOn⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma DrawArc.outer_vertex {Q} (d : DrawArc Q) (b : Bool) (v : Q)
    (h : (v : (EuclideanSpace ℝ (Fin 2))) ∈ d.outer b) : v = d.tip b := by
  obtain ⟨t, ht, hv⟩ := h
  rcases d.vertex v ⟨t, hv⟩ with hx | hy
  · cases b
    · exact hx
    · have he : t = 0 := d.inj (hv.trans ((congrArg Subtype.val hx).trans d.path.source.symm))
      have hle : hiCut ≤ 0 := he ▸ ht.1
      exact ((cuts.1.trans cuts.2.1).not_ge hle).elim
  · cases b
    · have he : t = 1 := d.inj (hv.trans ((congrArg Subtype.val hy).trans d.path.target.symm))
      have hle : 1 ≤ loCut := he ▸ ht.2
      exact ((cuts.2.1.trans cuts.2.2).not_ge hle).elim
    · exact hy
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma DrawArc.middle_avoids {Q} (d : DrawArc Q) (v : Q) :
    (v : (EuclideanSpace ℝ (Fin 2))) ∉ d.middle := by
  rintro ⟨t, ht, hv⟩
  rcases d.vertex v ⟨t, hv⟩ with hx | hy
  · have he : t = 0 := d.inj (hv.trans ((congrArg Subtype.val hx).trans d.path.source.symm))
    exact cuts.1.not_ge (he ▸ ht.1)
  · have he : t = 1 := d.inj (hv.trans ((congrArg Subtype.val hy).trans d.path.target.symm))
    exact cuts.2.2.not_ge (he ▸ ht.2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma DrawArc.side_unique {Q} (d : DrawArc Q) {b c : Bool} {z : (EuclideanSpace ℝ (Fin 2))}
    (hb : z ∈ d.outer b) (hc : z ∈ d.outer c) : b = c := by
  obtain ⟨t, ht, rfl⟩ := hb
  obtain ⟨u, hu, he⟩ := hc
  have := d.inj he
  subst u
  cases b <;> cases c
  · rfl
  · exact (cuts.2.1.not_ge (le_trans hu.1 ht.2)).elim
  · exact (cuts.2.1.not_ge (le_trans ht.1 hu.2)).elim
  · rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma DrawArc.middle_meets {Q} (d : DrawArc Q) (b : Bool) :
    (d.middle ∩ d.outer b).Nonempty := by
  cases b
  · exact ⟨d.path loCut, ⟨loCut, ⟨le_rfl, cuts.2.1.le⟩, rfl⟩,
      ⟨loCut, ⟨cuts.1.le, le_rfl⟩, rfl⟩⟩
  · exact ⟨d.path hiCut, ⟨hiCut, ⟨cuts.2.1.le, le_rfl⟩, rfl⟩,
      ⟨hiCut, ⟨le_rfl, cuts.2.2.le⟩, rfl⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem split_drawing (Q : Finset (EuclideanSpace ℝ (Fin 2))) (S : Finset Q) (E : Finset ℕ)
    (edge : ℕ → Finset Q) (curve : ℕ → Set (EuclideanSpace ℝ (Fin 2)))
    (hd : ∀ i ∈ E, ∃ x y : Q, x ≠ y ∧ edge i = {x,y} ∧
      ∃ γ : Path (x : (EuclideanSpace ℝ (Fin 2))) (y : (EuclideanSpace ℝ (Fin 2))), Function.Injective γ ∧ curve i = range γ ∧
        ∀ v : Q, (v : (EuclideanSpace ℝ (Fin 2))) ∈ curve i → v ∈ edge i)
    (hcross : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → curve i ∩ curve j ⊆
      Subtype.val '' ((edge i ∩ edge j : Finset Q) : Set Q)) :
    ∃ (B : S → Set (EuclideanSpace ℝ (Fin 2))) (C : E → Set (EuclideanSpace ℝ (Fin 2))),
      (∀ v, (B v).Nonempty ∧ IsCompact (B v) ∧ IsPreconnected (B v)) ∧
      (∀ e, IsCompact (C e) ∧ IsPreconnected (C e)) ∧
      (∀ v w, v ≠ w → Disjoint (B v) (B w)) ∧
      (∀ e f, e ≠ f → Disjoint (C e) (C f)) ∧
      (∀ e v, ¬ Disjoint (C e) (B v) ↔ v.val ∈ edge e.val) := by
  classical
  have arcs (e : E) : ∃ d : DrawArc Q, edge e.val = {d.src,d.dst} ∧
      curve e.val = range d.path := by
    obtain ⟨x,y,_,hed,γ,hi,hγ,hv⟩ := hd e e.2
    refine ⟨⟨x,y,γ,hi,fun v h => ?_⟩, hed, hγ⟩
    simpa only [hed, Finset.mem_insert, Finset.mem_singleton] using hv v (hγ ▸ h)
  choose d ends full using arcs
  have crossing {e f : E} (hef : e ≠ f) {z : (EuclideanSpace ℝ (Fin 2))} (he : z ∈ range (d e).path)
      (hf : z ∈ range (d f).path) : ∃ v : Q, (v : (EuclideanSpace ℝ (Fin 2))) = z := by
    have h := hcross e e.2 f f.2 (fun h => hef (Subtype.ext h))
      ⟨(full e).symm ▸ he, (full f).symm ▸ hf⟩
    exact ⟨h.choose,h.choose_spec.2⟩
  let tips (v : S) := {p : E × Bool // (d p.1).tip p.2 = v.val}
  let part (v : S) : Option (tips v) → Set (EuclideanSpace ℝ (Fin 2))
    | none => {(v.val : (EuclideanSpace ℝ (Fin 2)))}
    | some p => (d p.val.1).outer p.val.2
  let B (v : S) := ⋃ k, part v k
  have piece (v : S) (k : Option (tips v)) :
      (v.val : (EuclideanSpace ℝ (Fin 2))) ∈ part v k ∧ IsCompact (part v k) ∧ IsPreconnected (part v k) := by
    cases k with
    | none => exact ⟨mem_singleton _, isCompact_singleton, isPreconnected_singleton⟩
    | some p => simpa only [part, ← p.property] using (d p.val.1).outer_props p.val.2
  have memB {v : S} {z : (EuclideanSpace ℝ (Fin 2))} (h : z ∈ B v) :
      z = (v.val : (EuclideanSpace ℝ (Fin 2))) ∨ ∃ e b, (d e).tip b = v.val ∧ z ∈ (d e).outer b := by
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    cases k with
    | none => exact Or.inl hk
    | some p => exact Or.inr ⟨_,_,p.property,hk⟩
  have vertexB {v : S} (x : Q) (h : (x : (EuclideanSpace ℝ (Fin 2))) ∈ B v) : x = v.val := by
    rcases memB h with hx | ⟨e,b,ht,hx⟩
    · exact Subtype.ext hx
    · exact ((d e).outer_vertex b x hx).trans ht
  have wholeOuter {e : E} {b z} (h : z ∈ (d e).outer b) : z ∈ range (d e).path :=
    ⟨h.choose, h.choose_spec.2⟩
  have wholeMiddle {e : E} {z} (h : z ∈ (d e).middle) : z ∈ range (d e).path :=
    ⟨h.choose, h.choose_spec.2⟩
  refine ⟨B,fun e => (d e).middle, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    exact ⟨⟨_,mem_iUnion.mpr ⟨none,(piece v none).1⟩⟩,
      isCompact_iUnion (fun k => (piece v k).2.1),
      isPreconnected_iUnion ⟨_,mem_iInter.mpr (fun k => (piece v k).1)⟩
        (fun k => (piece v k).2.2)⟩
  · exact fun e => ⟨isCompact_Icc.image (d e).path.continuous,
      isPreconnected_Icc.image _ (d e).path.continuous.continuousOn⟩
  · intro v w hne
    apply disjoint_left.mpr
    intro z hv hw
    apply hne
    apply Subtype.ext
    rcases memB hv with rfl | ⟨e,b,ht,he⟩
    · exact vertexB _ hw
    rcases memB hw with rfl | ⟨f,c,hu,hf⟩
    · exact (vertexB _ hv).symm
    by_cases h : e = f
    · subst f
      rw [← ht, ← hu, (d e).side_unique he hf]
    · obtain ⟨x,rfl⟩ := crossing h (wholeOuter he) (wholeOuter hf)
      exact (vertexB x hv).symm.trans (vertexB x hw)
  · intro e f hne
    apply disjoint_left.mpr
    intro z he hf
    obtain ⟨x,rfl⟩ := crossing hne (wholeMiddle he) (wholeMiddle hf)
    exact (d e).middle_avoids x he
  · intro e v
    constructor
    · intro hn
      obtain ⟨z, he, hv⟩ := not_disjoint_iff.mp hn
      rcases memB hv with rfl | ⟨f,b,ht,hf⟩
      · exact ((d e).middle_avoids _ he).elim
      by_cases h : e = f
      · subst f
        rw [ends, ← ht]
        cases b <;> simp [DrawArc.tip]
      · obtain ⟨x,rfl⟩ := crossing h (wholeMiddle he) (wholeOuter hf)
        exact ((d e).middle_avoids x he).elim
    · intro hv
      have side : ∃ b, (d e).tip b = v.val := by
        rw [ends, Finset.mem_insert, Finset.mem_singleton] at hv
        exact hv.elim (fun h => ⟨false,h.symm⟩) (fun h => ⟨true,h.symm⟩)
      obtain ⟨b,hb⟩ := side
      obtain ⟨z,hz,hleg⟩ := (d e).middle_meets b
      exact not_disjoint_iff.mpr ⟨z,hz,mem_iUnion.mpr ⟨some (⟨(e,b),hb⟩ : tips v),hleg⟩⟩
end OMA.Grid652
namespace OMA.Grid652
open Set
open scoped EuclideanGeometry Classical
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem plane_drawing_bound (Q : Finset (EuclideanSpace ℝ (Fin 2))) (S : Finset Q) (E : Finset ℕ)
    (edge : ℕ → Finset Q) (curve : ℕ → Set (EuclideanSpace ℝ (Fin 2)))
    (hd : ∀ i ∈ E, ∃ x y : Q, x ≠ y ∧ edge i = {x,y} ∧
      ∃ γ : Path (x : (EuclideanSpace ℝ (Fin 2))) (y : (EuclideanSpace ℝ (Fin 2))), Function.Injective γ ∧ curve i = range γ ∧
        ∀ v : Q, (v : (EuclideanSpace ℝ (Fin 2))) ∈ curve i → v ∈ edge i)
    (inside : ∀ i ∈ E, edge i ⊆ S) (inj : Set.InjOn edge (E : Set ℕ))
    (cross : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → curve i ∩ curve j ⊆
      Subtype.val '' ((edge i ∩ edge j : Finset Q) : Set Q)) : E.card ≤ 3 * S.card := by
  classical
  have ep (e : E) : ∃ s t : S, s ≠ t ∧ edge e.val = {s.val,t.val} := by
    obtain ⟨x,y,hne,hed,_⟩ := hd e e.2
    have hx := inside e e.2 (show x ∈ edge e.val by simp [hed])
    have hy := inside e e.2 (show y ∈ edge e.val by simp [hed])
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,fun h => hne (congrArg Subtype.val h),hed⟩
  choose s t hne hed using ep
  have simple : Function.Injective (fun e => ({s e,t e} : Finset S)) := by
    intro e f h
    apply Subtype.ext
    apply inj e.2 f.2
    rw [hed e, hed f]
    simpa using congrArg (Finset.image (Subtype.val : S → Q)) h
  obtain ⟨B,C,hB,hC,hBB,hCC,ht⟩ := split_drawing Q S E edge curve hd cross
  have touch (e : E) (v : S) : ¬ Disjoint (C e) (B v) ↔ s e = v ∨ t e = v := by
    rw [ht, hed e, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.imp (fun h => Subtype.ext h.symm) (fun h => Subtype.ext h.symm)
    · exact fun h => h.imp (fun h => congrArg Subtype.val h.symm) (fun h => congrArg Subtype.val h.symm)
  simpa using grid_patch_bound s t hne simple B C hB hC hBB hCC touch
end OMA.Grid652
end
namespace OMA.Crossing
open Finset
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem samples_containing {V : Type*} [Fintype V] [DecidableEq V] (r : ℕ) (A : Finset V) :
    (univ.filter (fun f : V → Fin (r+1) => A ⊆ (univ.filter (fun v => f v = 0)))).card =
      (r+1)^(Fintype.card V-A.card) := by
  classical
  let t (v : V) : Finset (Fin (r+1)) := if v ∈ A then {0} else univ
  have he : univ.filter (fun f : V → Fin (r+1) => A ⊆ (univ.filter (fun v => f v = 0))) = Fintype.piFinset t := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h v
      by_cases hv : v ∈ A
      · have hv' := h hv
        simpa [t,hv] using hv'
      · simp [t,hv]
    · intro h v hv
      have hv' := h v
      simpa [t,hv] using hv'
  rw [he, Fintype.card_piFinset]
  have hc (v : V) : (t v).card = if v ∈ A then 1 else r+1 := by
    by_cases hv : v ∈ A <;> simp [t,hv]
  simp_rw [hc]
  rw [prod_ite]
  simp [show (univ.filter fun v => v ∉ A) = Aᶜ by ext; simp, card_compl]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem sum_surviving {V α : Type*} [Fintype V] [DecidableEq V]
    (r j : ℕ) (E : Finset α) (verts : α → Finset V) (hj : ∀ e ∈ E, (verts e).card = j) :
    ∑ f : V → Fin (r+1), (E.filter (fun e => verts e ⊆ (univ.filter (fun v => f v = 0)))).card =
      E.card * (r+1)^(Fintype.card V-j) := by
  classical
  calc
    _ = ∑ e ∈ E, (univ.filter (fun f : V → Fin (r+1) => verts e ⊆ (univ.filter (fun v => f v = 0)))).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := (univ : Finset (V → Fin (r+1)))) (t := E)
        (fun (f : V → Fin (r+1)) (e : α) => verts e ⊆ univ.filter (fun v => f v = 0))
    _ = _ := by
      simp only [samples_containing]
      rw [sum_congr rfl (fun e he => by rw [hj e he])]
      simp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem sample_crossing_bound {V α β : Type*} [Fintype V] [DecidableEq V]
    (E : Finset α) (C : Finset β) (edge : α → Finset V) (cross : β → Finset V)
    (he : ∀ e ∈ E, (edge e).card = 2) (hc : ∀ c ∈ C, (cross c).card = 4)
    (hV : 4 ≤ Fintype.card V)
    (planar : ∀ S : Finset V, (E.filter (fun e => edge e ⊆ S)).card ≤
        3 * S.card + (C.filter (fun c => cross c ⊆ S)).card)
    (r : ℕ) (hr : 1 ≤ r) :
    E.card * r^2 ≤ 3 * Fintype.card V * r^3 + C.card := by
  classical
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  let n := Fintype.card V
  have h := sum_le_sum (s := (univ : Finset (V → Fin (r+1)))) (fun f _ => planar ((univ.filter (fun v => f v = 0))))
  have hvertex (f : V → Fin (r+1)) :
      (univ.filter (fun e : V => ({e} : Finset V) ⊆ (univ.filter (fun v => f v = 0)))).card = ((univ.filter (fun v => f v = 0))).card := by simp
  have hvertices := sum_surviving (V := V) r 1 univ (fun e : V => {e}) (by simp)
  simp_rw [hvertex,card_univ] at hvertices
  rw [sum_add_distrib, ← mul_sum, hvertices, sum_surviving _ _ _ _ he, sum_surviving _ _ _ _ hc] at h
  have hpow (j : ℕ) (hj : j ≤ 4) :
      (r+1)^(Fintype.card V-j) = (r+1)^(4-j) * (r+1)^(Fintype.card V-4) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow 2 (by decide), hpow 1 (by decide)] at h
  norm_num at h
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < r+1) (n-4))
  simpa only [n, Nat.succ_eq_add_one, add_mul, mul_assoc] using h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem cubic_crossing_bound {V α β : Type*} [Fintype V] [DecidableEq V]
    (E : Finset α) (C : Finset β) (edge : α → Finset V) (cross : β → Finset V)
    (he : ∀ e ∈ E, (edge e).card = 2) (hc : ∀ c ∈ C, (cross c).card = 4)
    (hV : 4 ≤ Fintype.card V) (hdense : 12 * Fintype.card V ≤ E.card)
    (planar : ∀ S : Finset V, (E.filter (fun e => edge e ⊆ S)).card ≤
        3 * S.card + (C.filter (fun c => cross c ⊆ S)).card) :
    E.card^3 ≤ 288 * (Fintype.card V)^2 * C.card := by
  let n := Fintype.card V
  let r := E.card / (6*n)
  have hn : 0 < n := by dsimp [n]; omega
  have hr : 1 ≤ r := (Nat.le_div_iff_mul_le (by omega)).mpr (by dsimp [n] at *; omega)
  have hsplit := sample_crossing_bound E C edge cross he hc hV planar r hr
  have hu : r * (6*n) ≤ E.card := Nat.div_mul_le_self _ _
  have hq : E.card ≤ 12*n*r := by
    have hlt : E.card < (r+1)*(6*n) := (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self r)
    have hrr : r+1 ≤ 2*r := by omega
    exact hlt.le.trans ((Nat.mul_le_mul_right _ hrr).trans_eq (by ring))
  have hcross : E.card*r^2 ≤ 2*C.card := by
    change E.card * r^2 ≤ 3*n*r^3 + C.card at hsplit
    nlinarith only [hsplit, Nat.mul_le_mul_right (r^2) hu]
  calc
    E.card^3 = E.card^2 * E.card := by ring
    _ ≤ (12*n*r)^2 * E.card := by gcongr
    _ = (144*n^2) * (E.card*r^2) := by ring
    _ ≤ (144*n^2) * (2*C.card) := Nat.mul_le_mul_left _ hcross
    _ = _ := by change _ = 288*n^2*C.card; ring
end OMA.Crossing
namespace OMA.R_Erdos1069_erdos_1069_R1
open Finset EuclideanGeometry
open scoped EuclideanGeometry Classical
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def H1 : Prop :=
  ∀ (Q : Finset (EuclideanSpace ℝ (Fin 2))) (S : Finset Q) (E : Finset ℕ) (edge : ℕ → Finset Q) (curve : ℕ → Set (EuclideanSpace ℝ (Fin 2))),
  (∀ i ∈ E, ∃ x y : Q, x ≠ y ∧ edge i = {x,y} ∧
    curve i = segment ℝ (x : (EuclideanSpace ℝ (Fin 2))) (y : (EuclideanSpace ℝ (Fin 2))) ∧
      ∀ v : Q, (v : (EuclideanSpace ℝ (Fin 2))) ∈ curve i → v ∈ edge i) →
  (∀ i ∈ E, edge i ⊆ S) → Set.InjOn edge (E : Set ℕ) →
  (∀ i ∈ E, ∀ j ∈ E, i ≠ j → curve i ∩ curve j ⊆ Subtype.val '' ((edge i ∩ edge j : Finset Q) : Set Q)) →
  E.card ≤ 3 * S.card
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def H2 : Prop :=
  ∀ (Q : Finset (EuclideanSpace ℝ (Fin 2))) (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) (k : ℕ), 2 ≤ k →
  (∀ l ∈ L, IsLine l ∧ k ≤ ((Q : Set (EuclideanSpace ℝ (Fin 2))) ∩ (l : Set (EuclideanSpace ℝ (Fin 2)))).ncard) →
  ∃ (E : Finset ℕ) (edge : ℕ → Finset Q) (curve : ℕ → Set (EuclideanSpace ℝ (Fin 2))) (C : Finset (ℕ × ℕ)),
  (∀ i ∈ E, ∃ x y : Q, x ≠ y ∧ edge i = {x,y} ∧
    curve i = segment ℝ (x : (EuclideanSpace ℝ (Fin 2))) (y : (EuclideanSpace ℝ (Fin 2))) ∧
    ∀ v : Q, (v : (EuclideanSpace ℝ (Fin 2))) ∈ curve i → v ∈ edge i) ∧
  Set.InjOn edge (E : Set ℕ) ∧
  (∀ i ∈ E, ∀ j ∈ E, i ≠ j → (i,j) ∉ C → curve i ∩ curve j ⊆ Subtype.val '' ((edge i ∩ edge j : Finset Q) : Set Q)) ∧
  (∀ ij ∈ C, (edge ij.1 ∪ edge ij.2).card = 4) ∧
  (k-1)*L.card ≤ E.card ∧ C.card ≤ L.card^2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem induced_edges {Q : Finset (EuclideanSpace ℝ (Fin 2))} (planar : H1) (E : Finset ℕ) (edge : ℕ → Finset Q)
    (curve : ℕ → Set (EuclideanSpace ℝ (Fin 2))) (C : Finset (ℕ × ℕ))
    (drawn : ∀ i ∈ E, ∃ x y : Q, x ≠ y ∧ edge i = {x,y} ∧
      curve i = segment ℝ (x : (EuclideanSpace ℝ (Fin 2))) (y : (EuclideanSpace ℝ (Fin 2))) ∧
        ∀ v : Q, (v : (EuclideanSpace ℝ (Fin 2))) ∈ curve i → v ∈ edge i)
    (inj : Set.InjOn edge (E : Set ℕ))
    (meet : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → (i,j) ∉ C → curve i ∩ curve j ⊆ Subtype.val '' ((edge i ∩ edge j : Finset Q) : Set Q))
    (S : Finset Q) : (E.filter (fun i => edge i ⊆ S)).card ≤ 3 * S.card +
      (C.filter (fun ij => edge ij.1 ∪ edge ij.2 ⊆ S)).card := by
  let F := E.filter (fun i => edge i ⊆ S)
  let K := C.filter (fun ij => edge ij.1 ∪ edge ij.2 ⊆ S)
  let G := F \ K.image Prod.fst
  have hsub {i} (hi : i ∈ G) : i ∈ F := (mem_sdiff.mp hi).1
  have hE {i} (hi : i ∈ G) : i ∈ E := (mem_filter.mp (hsub hi)).1
  have hgood : G.card ≤ 3 * S.card := by
    apply planar Q S G edge curve (fun i hi => drawn i (hE hi))
      (fun _ hi => (mem_filter.mp (hsub hi)).2) (fun _ hi _ hj eq => inj (hE hi) (hE hj) eq)
    intro i hi j hj hij
    apply meet i (hE hi) j (hE hj) hij
    intro hc
    exact (mem_sdiff.mp hi).2 (mem_image.mpr ⟨(i,j), mem_filter.mpr
      ⟨hc, union_subset (mem_filter.mp (hsub hi)).2 (mem_filter.mp (hsub hj)).2⟩, rfl⟩)
  calc F.card ≤ G.card + (K.image Prod.fst).card := card_le_card_sdiff_add_card
       _ ≤ 3 * S.card + K.card := Nat.add_le_add hgood card_image_le
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rich_estimate {n k m e c : ℕ} (hk : 2 ≤ k) (hs : k^2 ≤ n)
    (he : (k-1)*m ≤ e) (hc : c ≤ m^2) (cross : 12*n ≤ e → e^3 ≤ 288*n^2*c) :
    m * k^3 ≤ 2304*n^2 := by
  have hkm : k*m ≤ 2*e := by
    have h := Nat.mul_le_mul_right m (show k ≤ 2*(k-1) by omega)
    nlinarith only [he,h]
  by_cases dense : 12*n ≤ e
  · by_cases hm : m = 0
    · simp [hm]
    have hpow : (k*m)^3 ≤ (2*e)^3 := Nat.pow_le_pow_left hkm _
    have hbound := (cross dense).trans (Nat.mul_le_mul_left _ hc)
    apply Nat.le_of_mul_le_mul_left (c := m^2) _ (by positivity)
    nlinarith only [hpow,hbound]
  · have h : m*k ≤ 24*n := by nlinarith only [hkm, show e < 12*n by omega]
    calc m*k^3 = (m*k)*k^2 := by ring
         _ ≤ (24*n)*n := Nat.mul_le_mul h hs
         _ ≤ 2304*n^2 := by nlinarith
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → Erdos1069.Goal := by
  classical
  intro planar draw
  refine ⟨2304, by norm_num, ?_⟩
  intro n k Q hcard hk hk'
  subst n
  let L := (Erdos1069.richLines_finite Q hk).toFinset
  have hlines : ∀ l ∈ L, IsLine l ∧ k ≤ ((Q : Set (EuclideanSpace ℝ (Fin 2))) ∩ (l : Set (EuclideanSpace ℝ (Fin 2)))).ncard := by
    intro l hl
    change l ∈ Erdos1069.richLines Q k
    simpa only [L, Set.Finite.mem_toFinset] using hl
  obtain ⟨E,edge,curve,C,drawn,inj,meet,four,he,hc⟩ := draw Q L k hk hlines
  have hs : k^2 ≤ Q.card := by
    exact_mod_cast (Real.le_sqrt (by positivity) (by positivity)).mp hk'
  have hV : 4 ≤ Q.card := (by norm_num : 4 ≤ 2^2).trans ((Nat.pow_le_pow_left hk 2).trans hs)
  have two (i) (hi : i ∈ E) : (edge i).card = 2 := by
    obtain ⟨x,y,hne,he,_⟩ := drawn i hi
    simp [he,hne]
  have num := rich_estimate hk hs he hc (fun dense => by
    simpa only [Fintype.card_coe] using OMA.Crossing.cubic_crossing_bound E C edge
      (fun ij => edge ij.1 ∪ edge ij.2) two four
      (by simpa only [Fintype.card_coe] using hV) (by simpa only [Fintype.card_coe] using dense)
      (induced_edges planar E edge curve C drawn inj meet))
  rw [Set.ncard_eq_toFinset_card _ (Erdos1069.richLines_finite Q hk)]
  apply (le_div_iff₀ (by positivity : 0 < (k:ℝ)^3)).mpr
  exact_mod_cast num
end OMA.R_Erdos1069_erdos_1069_R1
namespace OMA.Segments1069
open Finset EuclideanGeometry
open scoped EuclideanGeometry Classical
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Chain (Q : Finset (EuclideanSpace ℝ (Fin 2))) (l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) where
  n : ℕ
  map : ℝ →ᵃ[ℝ] (EuclideanSpace ℝ (Fin 2))
  inj : Function.Injective map
  onLine : ∀ t, map t ∈ l
  param : Fin (n+1) ↪o ℝ
  vertex_mem : ∀ i, map (param i) ∈ Q
  covers : ∀ x ∈ Q, x ∈ l → ∃ i, map (param i) = x
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable def build (Q : Finset (EuclideanSpace ℝ (Fin 2))) (l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (hl : IsLine l) (hcard : 2 ≤ ((Q : Set (EuclideanSpace ℝ (Fin 2))) ∩ (l : Set (EuclideanSpace ℝ (Fin 2)))).ncard) :
    {A : Chain Q l // A.n + 1 = ((Q : Set (EuclideanSpace ℝ (Fin 2))) ∩ (l : Set (EuclideanSpace ℝ (Fin 2)))).ncard} := by
  classical
  apply Classical.choice
  let U := Q.filter (fun p => p ∈ l)
  have size : ((Q : Set (EuclideanSpace ℝ (Fin 2))) ∩ (l : Set (EuclideanSpace ℝ (Fin 2)))).ncard = U.card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext; simp [U]
  obtain ⟨a,_,b,_,hab,heq⟩ := Erdos211.mem_determinedLines.mp
    (Erdos211.determinedLines_eq.mpr ⟨hl,hcard⟩)
  let φ : ℝ →ᵃ[ℝ] (EuclideanSpace ℝ (Fin 2)) := AffineMap.lineMap a b
  have inj : Function.Injective φ := AffineMap.lineMap_injective _ hab
  have rep (x : U) : ∃ t : ℝ, φ t = x.val := by
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mp
    exact heq ▸ (mem_filter.mp x.property).2
  let t (x : U) := (rep x).choose
  have ht (x : U) : φ (t x) = x.val := (rep x).choose_spec
  have hinj : Function.Injective t := fun x y h => Subtype.ext ((ht x).symm.trans ((congrArg φ h).trans (ht y)))
  let F := (univ : Finset U).image t
  have count : F.card = U.card := (card_image_of_injective _ hinj).trans (by simp)
  let m := U.card - 1
  have hm : m+1 = U.card := by dsimp [m]; omega
  let θ := F.orderEmbOfFin (count.trans hm.symm)
  refine ⟨⟨⟨m,φ,inj,fun z => heq ▸ AffineMap.lineMap_mem_affineSpan_pair _ _ _,θ,?_,?_⟩,hm.trans size.symm⟩⟩
  · intro i
    obtain ⟨x,_,hx⟩ := mem_image.mp (F.orderEmbOfFin_mem (count.trans hm.symm) i)
    change φ (θ i) ∈ Q
    rw [← hx,ht]
    exact (mem_filter.mp x.property).1
  · intro x hx hxl
    let v : U := ⟨x,mem_filter.mpr ⟨hx,hxl⟩⟩
    have hf : t v ∈ F := mem_image.mpr ⟨v,mem_univ _,rfl⟩
    obtain ⟨i,hi⟩ := (F.orderIsoOfFin (count.trans hm.symm)).surjective ⟨t v,hf⟩
    exact ⟨i,(congrArg φ (congrArg Subtype.val hi)).trans (ht v)⟩
namespace Chain
variable {Q : Finset (EuclideanSpace ℝ (Fin 2))} {l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} (A : Chain Q l)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable def pt (i : Fin (A.n+1)) : Q := ⟨_,A.vertex_mem i⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable def edge (i : Fin A.n) : Finset Q := {A.pt i.castSucc, A.pt i.succ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def curve (i : Fin A.n) : Set (EuclideanSpace ℝ (Fin 2)) := segment ℝ (A.pt i.castSucc : (EuclideanSpace ℝ (Fin 2))) (A.pt i.succ : (EuclideanSpace ℝ (Fin 2)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pt_inj : Function.Injective A.pt := fun _ _ h => A.param.injective (A.inj (congrArg Subtype.val h))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem ends_ne (i : Fin A.n) : A.pt i.castSucc ≠ A.pt i.succ :=
  fun e => Fin.castSucc_lt_succ.ne (A.pt_inj e)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem edge_card (i : Fin A.n) : (A.edge i).card = 2 := by simp [edge,A.ends_ne]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem asInterval (i : Fin A.n) :
    A.curve i = A.map '' Set.Icc (A.param i.castSucc) (A.param i.succ) := by
  rw [← segment_eq_Icc (A.param.monotone Fin.castSucc_lt_succ.le), image_segment]
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem on (i : Fin A.n) {x : (EuclideanSpace ℝ (Fin 2))} (hx : x ∈ A.curve i) : x ∈ l := by
  obtain ⟨r,_,rfl⟩ := A.asInterval i ▸ hx
  exact A.onLine r
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mem_iff (i : Fin A.n) (v : Q) : (v : (EuclideanSpace ℝ (Fin 2))) ∈ A.curve i ↔ v ∈ A.edge i := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := A.covers v v.property (A.on i h)
    obtain ⟨r,hr,he⟩ := A.asInterval i ▸ h
    obtain rfl : r = A.param j := A.inj (he.trans hj.symm)
    have h₁ := A.param.le_iff_le.mp hr.1
    have h₂ := A.param.le_iff_le.mp hr.2
    have alleq : j = i.castSucc ∨ j = i.succ := by
      change i.val ≤ j.val at h₁
      change j.val ≤ i.val + 1 at h₂
      by_cases hj' : j.val = i.val
      · exact Or.inl (Fin.ext hj')
      · exact Or.inr (Fin.ext (by change j.val = i.val+1; omega))
    have e : A.pt j = v := Subtype.ext hj
    rcases alleq with rfl | rfl <;> simp [edge,← e]
  · intro h
    rcases mem_insert.mp h with rfl | h
    · exact left_mem_segment _ _ _
    obtain rfl := mem_singleton.mp h
    exact right_mem_segment _ _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem uniqueOutside {i j : Fin A.n} {x : (EuclideanSpace ℝ (Fin 2))} (hx : x ∉ Q)
    (hi : x ∈ A.curve i) (hj : x ∈ A.curve j) : i = j := by
  obtain ⟨r,hr,rfl⟩ := A.asInterval i ▸ hi
  obtain ⟨s,hs,eq⟩ := A.asInterval j ▸ hj
  obtain rfl := A.inj eq
  have forbid {u v : Fin A.n} (hlt : u < v) (hu : s ≤ A.param u.succ)
      (hv : A.param v.castSucc ≤ s) : False := by
    have ord : A.param u.succ ≤ A.param v.castSucc := A.param.monotone (by simpa using hlt)
    have heq := le_antisymm hv (hu.trans ord)
    exact hx (heq ▸ A.vertex_mem v.castSucc)
  rcases lt_trichotomy i j with h | h | h
  · exact (forbid h hr.2 hs.1).elim
  · exact h
  · exact (forbid h hs.2 hr.1).elim
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem simple {i j : Fin A.n} (he : A.edge i = A.edge j) : i = j := by
  have low (u v : Fin A.n) (h : A.edge u = A.edge v) : v ≤ u := by
    have hh : A.pt u.castSucc ∈ A.edge v := h ▸ mem_insert_self _ _
    rcases mem_insert.mp hh with hh | hh
    · exact le_of_eq ((Fin.castSucc_inj.mp (A.pt_inj hh)).symm)
    · have hv := congrArg Fin.val (A.pt_inj (mem_singleton.mp hh))
      change u.val = v.val + 1 at hv
      exact Fin.le_def.mpr (by omega)
  exact le_antisymm (low j i he.symm) (low i j he)
end Chain
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem unique_meet {l r : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} (hl : IsLine l) (hr : IsLine r)
    (hne : l ≠ r) {x y : (EuclideanSpace ℝ (Fin 2))} (xl : x ∈ l) (xr : x ∈ r) (yl : y ∈ l) (yr : y ∈ r) : x = y := by
  by_contra hxy
  exact hne ((Erdos211.line_pair_eq hl xl yl hxy).symm.trans (Erdos211.line_pair_eq hr xr yr hxy))
variable {Q : Finset (EuclideanSpace ℝ (Fin 2))} {L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))}
  (A : (l : L) → Chain Q l.val)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Tag := (l : L) × Fin (A l).n
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable abbrev endpoints (e : Tag A) := (A e.1).edge e.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev carrier (e : Tag A) := (A e.1).curve e.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma tagged_simple (lines : ∀ l : L, IsLine l.val) : Function.Injective (endpoints A) := by
  rintro ⟨l,i⟩ ⟨r,j⟩ eq
  change (A l).edge i = (A r).edge j at eq
  have same : l = r := by
    by_contra h
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < ((A l).edge i).card by rw [Chain.edge_card]; decide)
    have onl (v : Q) (hv : v ∈ (A l).edge i) : v.val ∈ l.val := (A l).on i (((A l).mem_iff i v).mpr hv)
    have onr (v : Q) (hv : v ∈ (A l).edge i) : v.val ∈ r.val := (A r).on j (((A r).mem_iff j v).mpr (eq ▸ hv))
    exact hxy (Subtype.ext (unique_meet (lines l) (lines r) (fun e => h (Subtype.ext e))
      (onl x hx) (onr x hx) (onl y hy) (onr y hy)))
  subst r
  obtain rfl := (A l).simple eq
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable def bad : Finset (Tag A × Tag A) :=
  univ.filter fun e => e.1 ≠ e.2 ∧ ∃ z : (EuclideanSpace ℝ (Fin 2)), z ∉ Q ∧ z ∈ carrier A e.1 ∧ z ∈ carrier A e.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma lines_ne {a b : Tag A} (h : (a,b) ∈ bad A) : a.1 ≠ b.1 := by
  rcases a with ⟨l,i⟩; rcases b with ⟨r,j⟩
  obtain ⟨hne,z,hz,hi,hj⟩ := (mem_filter.mp h).2
  change l ≠ r
  rintro rfl
  have eq : i = j := (A l).uniqueOutside hz hi hj
  subst j
  exact hne rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma bad_card (lines : ∀ l : L, IsLine l.val) : (bad A).card ≤ L.card^2 := by
  let code (u : bad A) : L × L := (u.val.1.1,u.val.2.1)
  have inj : Function.Injective code := by
    rintro ⟨⟨⟨l,i⟩,⟨r,j⟩⟩,hu⟩ ⟨⟨⟨l',i'⟩,⟨r',j'⟩⟩,hv⟩ eq
    obtain ⟨e₁,e₂⟩ : l = l' ∧ r = r' := Prod.mk.inj eq
    subst l'; subst r'
    obtain ⟨_,x,hx,hi,hj⟩ := (mem_filter.mp hu).2
    obtain ⟨_,y,hy,hi',hj'⟩ := (mem_filter.mp hv).2
    have hne : l ≠ r := lines_ne A hu
    obtain rfl := unique_meet (lines l) (lines r) (fun e => hne (Subtype.ext e))
      ((A l).on i hi) ((A r).on j hj) ((A l).on i' hi') ((A r).on j' hj')
    obtain rfl := (A l).uniqueOutside hy hi hi'
    obtain rfl := (A r).uniqueOutside hy hj hj'
    rfl
  simpa [sq] using Fintype.card_le_of_injective code inj
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma four {a b : Tag A} (lines : ∀ l : L, IsLine l.val) (hab : (a,b) ∈ bad A) :
    (endpoints A a ∪ endpoints A b).card = 4 := by
  obtain ⟨_,z,hz,ha,hb⟩ := (mem_filter.mp hab).2
  have hd : Disjoint (endpoints A a) (endpoints A b) := by
    refine disjoint_left.mpr fun v hv hw => ?_
    have e : (v : (EuclideanSpace ℝ (Fin 2))) = z := unique_meet (lines a.1) (lines b.1)
      (fun e => lines_ne A hab (Subtype.ext e))
      ((A _).on a.2 (((A _).mem_iff a.2 v).mpr hv)) ((A _).on b.2 (((A _).mem_iff b.2 v).mpr hw))
      ((A _).on a.2 ha) ((A _).on b.2 hb)
    exact hz (e ▸ v.property)
  rw [card_union_of_disjoint hd,Chain.edge_card,Chain.edge_card]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem drawing : ∀ (Q : Finset (EuclideanSpace ℝ (Fin 2))) (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) (k : ℕ), 2 ≤ k →
  (∀ l ∈ L, IsLine l ∧ k ≤ ((Q : Set (EuclideanSpace ℝ (Fin 2))) ∩ (l : Set (EuclideanSpace ℝ (Fin 2)))).ncard) →
  ∃ (E : Finset ℕ) (edge : ℕ → Finset Q) (curve : ℕ → Set (EuclideanSpace ℝ (Fin 2))) (C : Finset (ℕ × ℕ)),
  (∀ i ∈ E, ∃ x y : Q, x ≠ y ∧ edge i = {x,y} ∧
    curve i = segment ℝ (x : (EuclideanSpace ℝ (Fin 2))) (y : (EuclideanSpace ℝ (Fin 2))) ∧
    ∀ v : Q, (v : (EuclideanSpace ℝ (Fin 2))) ∈ curve i → v ∈ edge i) ∧
  Set.InjOn edge (E : Set ℕ) ∧
  (∀ i ∈ E, ∀ j ∈ E, i ≠ j → (i,j) ∉ C → curve i ∩ curve j ⊆ Subtype.val '' ((edge i ∩ edge j : Finset Q) : Set Q)) ∧
  (∀ ij ∈ C, (edge ij.1 ∪ edge ij.2).card = 4) ∧
  (k-1)*L.card ≤ E.card ∧ C.card ≤ L.card^2 := by
  intro Q L k hk hl
  let A (l : L) := (build Q l.val (hl l.val l.property).1 (hk.trans (hl l.val l.property).2)).val
  have hline (l : L) := (hl l.val l.property).1
  have count (l : L) : k-1 ≤ (A l).n := by
    have h := (build Q l.val (hl l.val l.property).1 (hk.trans (hl l.val l.property).2)).property
    change (A l).n + 1 = _ at h
    have := (hl l.val l.property).2
    omega
  let encode (e : Tag A) : ℕ := (Fintype.equivFin (Tag A) e).val
  have inj : Function.Injective encode := Fin.val_injective.comp (Fintype.equivFin _).injective
  let both := Prod.map encode encode
  let E := univ.image encode
  let C := (bad A).image both
  let edge := Function.extend encode (endpoints A) (fun _ => ∅)
  let curve := Function.extend encode (carrier A) (fun _ => ∅)
  have e_eq (x : Tag A) : edge (encode x) = endpoints A x := inj.extend_apply _ _ x
  have c_eq (x : Tag A) : curve (encode x) = carrier A x := inj.extend_apply _ _ x
  have hE : E.card = Fintype.card (Tag A) := (card_image_of_injective univ inj).trans card_univ
  refine ⟨E,edge,curve,C,?_,?_,?_,?_,?_,card_image_le.trans (bad_card A hline)⟩
  · intro i hi
    obtain ⟨⟨l,j⟩,_,rfl⟩ := mem_image.mp hi
    rw [e_eq,c_eq]
    exact ⟨_,_,(A l).ends_ne j,rfl,rfl,fun v => ((A l).mem_iff j v).mp⟩
  · intro i hi j hj he
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    obtain ⟨y,_,rfl⟩ := mem_image.mp hj
    rw [e_eq,e_eq] at he
    exact congrArg encode (tagged_simple A hline he)
  · intro i hi j hj hne he z hz
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,rfl⟩ := mem_image.mp hj
    obtain ⟨ha,hb⟩ := hz
    rw [c_eq] at ha hb
    have hzQ : z ∈ Q := by
      by_contra h
      exact he (mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_univ _,fun eq => hne (congrArg encode eq),z,h,ha,hb⟩,rfl⟩)
    refine ⟨⟨z,hzQ⟩,?_,rfl⟩
    rw [e_eq,e_eq]
    exact mem_inter.mpr ⟨((A a.1).mem_iff _ _).mp ha,((A b.1).mem_iff _ _).mp hb⟩
  · intro ij hij
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hij
    change (edge (encode a) ∪ edge (encode b)).card = 4
    rw [e_eq,e_eq]
    exact four A hline hab
  · rw [hE,Fintype.card_sigma]
    calc (k-1)*L.card = ∑ _l : L, (k-1) := by simp [Nat.mul_comm]
         _ ≤ ∑ l : L, Fintype.card (Fin (A l).n) := sum_le_sum fun l _ => by simpa using count l
end OMA.Segments1069
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem OMA.SzTrotterSolution : Erdos1069.Goal := by
  apply OMA.R_Erdos1069_erdos_1069_R1.main _ OMA.Segments1069.drawing
  intro Q S E edge curve drawn
  apply OMA.Grid652.plane_drawing_bound Q S E edge curve
  intro i hi
  obtain ⟨x,y,hne,he,hc,hv⟩ := drawn i hi
  refine ⟨x,y,hne,he,Path.segment x.val y.val,?_,hc.trans (Path.range_segment _ _).symm,hv⟩
  exact (AffineMap.lineMap_injective ℝ (fun h => hne (Subtype.ext h))).comp Subtype.val_injective
end
section
namespace OrchardRoots.Sweep
open Finset
open scoped Classical
noncomputable section
variable {i : ℕ} {P : Type} {A : Finset P} {f : ℕ → P → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def below (f : ℕ → P → ℝ) (i : ℕ) (p q : P) : ℕ := if f i q < f i p then 1 else 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def rank (A : Finset P) (f : ℕ → P → ℝ) (i : ℕ) (p : P) : ℕ :=
  ∑ q ∈ A, below f i p q
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma rank_card (A : Finset P) (f : ℕ → P → ℝ) (i : ℕ) (p : P) :
    rank A f i p = (A.filter fun q => f i q < f i p).card := by
  simp [rank,below]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma rank_le (A : Finset P) (f : ℕ → P → ℝ) (i : ℕ) (p : P) :
    rank A f i p ≤ A.card := by
  rw [rank_card]
  exact card_filter_le ..
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma same_level {p q : P} (eq : f i p = f i q) :
    rank A f i p = rank A f i q := by
  rw [rank_card,rank_card,eq]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma rank_lt {p q : P} (hp : p ∈ A) (lt : f i p < f i q) :
    rank A f i p < rank A f i q := by
  rw [rank_card,rank_card]
  apply card_lt_card
  constructor
  · intro r hr
    obtain ⟨m,h⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨m,h.trans lt⟩
  intro sub
  exact lt_irrefl _ (mem_filter.mp (sub (mem_filter.mpr ⟨hp,lt⟩))).2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Once (f : ℕ → P → ℝ) := ∀ p q, Monotone (fun i => below f i p q) ∨
  Antitone (fun i => below f i p q)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma linear_once (u v : P → ℝ) {t : ℕ → ℝ} (s : Monotone t) :
    Once (fun i p => u p+t i*v p) := by
  intro p q
  rcases le_total (v q) (v p) with a|a
  · left
    intro i j h
    have d := mul_nonneg (sub_nonneg.mpr (s h)) (sub_nonneg.mpr a)
    simp only [below]
    split_ifs <;> first | omega | nlinarith
  right
  intro i j h
  have d := mul_nonneg (sub_nonneg.mpr (s h)) (sub_nonneg.mpr a)
  simp only [below]
  split_ifs <;> first | omega | nlinarith
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def cost (g : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n, Nat.dist (g i) (g (i+1))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma cost_le (g : ℕ → ℕ) (n : ℕ) (bd : ∀ i, g i ≤ 1) (h : Monotone g ∨ Antitone g) :
    cost g n ≤ 1 := by
  have eq : cost g n = Nat.dist (g 0) (g n) := by
    induction n with
    | zero => simp [cost]
    | succ n ih =>
      unfold cost at *
      rw [sum_range_succ,ih]
      have ordered (a b c : ℕ) (d : a ≤ b ∧ b ≤ c ∨ c ≤ b ∧ b ≤ a) :
          Nat.dist a b + Nat.dist b c = Nat.dist a c := by
        unfold Nat.dist
        omega
      apply ordered
      rcases h with t|t
      · exact Or.inl ⟨t (Nat.zero_le n), t (Nat.le_succ n)⟩
      exact Or.inr ⟨t (Nat.le_succ n), t (Nat.zero_le n)⟩
  rw [eq]
  have a := bd 0
  have b := bd n
  unfold Nat.dist
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma dist_sum (A : Finset P) (u v : P → ℕ) :
    Nat.dist (∑ p ∈ A, u p) (∑ p ∈ A, v p) ≤ ∑ p ∈ A, Nat.dist (u p) (v p) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p A hp ih =>
    rw [sum_insert hp,sum_insert hp,sum_insert hp]
    have h (a b c d : ℕ) : Nat.dist (a+c) (b+d) ≤ Nat.dist a b + Nat.dist c d := by
      unfold Nat.dist
      omega
    exact (h ..).trans (Nat.add_le_add_left ih _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rank_cost (s : Once f) (A : Finset P) (p : P) (n : ℕ) :
    cost (fun i => rank A f i p) n ≤ A.card := by
  unfold cost rank
  refine (sum_le_sum (s := range n) (fun i _ => dist_sum A (below f i p) (below f (i+1) p))).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (g := fun _ => 1) (fun q _ => cost_le (fun i => below f i p q) n ?_
    (s p q))).trans_eq (by simp)
  intro i
  unfold below
  split <;> omega
end
end OrchardRoots.Sweep
end
section
namespace OrchardRoots.Sweep
open Finset
open scoped Classical
noncomputable section
variable {P : Type} {A : Finset P} {f : ℕ → P → ℝ} {m b k n i j : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def tent (m b r : ℕ) := m - (m*b-r) - (r+1-(m*b+m))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma tent_full (mp : 0 < m) (r : ℕ) : tent m (r/m) r = m := by
  have a := Nat.mul_div_le r m
  have d := Nat.lt_mul_div_succ r mp
  rw [mul_add,mul_one] at d
  unfold tent
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma tent_move (m b r t : ℕ) : tent m b t - tent m b r ≤ Nat.dist r t := by
  unfold tent Nat.dist
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma tent_blocks (mp : 0 < m) (B : Finset ℕ) (r t : ℕ) :
    ∑ b ∈ B, (tent m b t - tent m b r) ≤ 3 * Nat.dist r t := by
  let U := B.filter fun b => 0 < tent m b t
  have sub : U ⊆ Ico (t/m-1) (t/m+2) := by
    intro a ha
    have h := (mem_filter.mp ha).2
    unfold tent at h
    have l : t/m < a + 2 := by
      rw [Nat.div_lt_iff_lt_mul mp, mul_comm, mul_add, mul_two]
      omega
    have d : t < m*(t/m + 1) := Nat.lt_mul_div_succ t mp
    have u : a < t/m + 2 := by
      apply (Nat.mul_lt_mul_left mp).mp
      rw [mul_add,mul_one] at d
      rw [mul_add,mul_two]
      omega
    exact mem_Ico.mpr ⟨by omega,u⟩
  have sz : U.card ≤ 3 := (card_le_card sub).trans (by rw [Nat.card_Ico]; omega)
  rw [← sum_subset (filter_subset _ B : U ⊆ B) (by
    intro a ha no
    have t0 : ¬ 0 < tent m a t := fun e => no (mem_filter.mpr ⟨ha,e⟩)
    omega)]
  exact (sum_le_sum (fun a _ => tent_move m a r t)).trans (by
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ sz)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def stock (A : Finset P) (f : ℕ → P → ℝ) (m b i : ℕ) (p : P) :=
  tent m b (rank A f i p)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def growth (A : Finset P) (f : ℕ → P → ℝ) (m b i : ℕ) (p : P) :=
  stock A f m b (i+1) p - stock A f m b i p
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def clock (A : Finset P) (f : ℕ → P → ℝ) (m b n : ℕ) :=
  ∑ i ∈ range n, ∑ p ∈ A, growth A f m b i p
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem clocks_le (mp : 0 < m) (s : Once f) (A : Finset P) (B : Finset ℕ) (n : ℕ) :
    ∑ b ∈ B, clock A f m b n ≤ 3*A.card^2 := by
  unfold clock
  simp only [sum_comm (s := B)]
  rw [sum_comm]
  refine (sum_le_sum (g := fun _ => 3*A.card) (fun p _ => ?_)).trans (by
    rw [sum_const,smul_eq_mul];exact le_of_eq (by ring))
  refine (sum_le_sum (fun i _ => tent_blocks mp B (rank A f i p) (rank A f (i+1) p))).trans ?_
  rw [← mul_sum]
  exact Nat.mul_le_mul_left _ (rank_cost s A p n)
end
end OrchardRoots.Sweep
end
section
namespace OrchardRoots.Sweep
open Finset
open scoped Classical
noncomputable section
variable {P : Type} {A : Finset P} {f : ℕ → P → ℝ} {m b k n i j : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Limited (A : Finset P) (f : ℕ → P → ℝ) (k : ℕ) :=
  ∀ i y, (A.filter (fun p => f i p = y)).card ≤ k
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma ranks_limited (cap : Limited A f k) (i r : ℕ) :
    (A.filter (fun p => rank A f i p = r)).card ≤ k := by
  let T := A.filter (fun p => rank A f i p = r)
  change T.card ≤ k
  rcases T.eq_empty_or_nonempty with e|⟨p,hp⟩
  · rw [e,card_empty]
    omega
  have ⟨a,d⟩ := mem_filter.mp hp
  refine (card_le_card ?_).trans (cap i (f i p))
  intro q hq
  obtain ⟨c,g⟩ := mem_filter.mp hq
  refine mem_filter.mpr ⟨c,?_⟩
  rcases lt_trichotomy (f i q) (f i p) with l | eq | l
  · exact absurd (rank_lt c l) (by omega)
  · exact eq
  exact absurd (rank_lt a l) (by omega)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma initial (cap : Limited A f k) (m b i : ℕ) :
    ∑ p ∈ A, stock A f m b i p ≤ 3*k*m^2 := by
  let T := A.filter fun p => 0 < stock A f m b i p
  let R := Ico (m*b-m) (m*b+2*m)
  have maps : Set.MapsTo (rank A f i) (↑T) (↑R) := by
    intro p hp
    have h := (mem_filter.mp hp).2
    unfold stock tent at h
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have size : T.card ≤ (3*m)*k := by
    rw [card_eq_sum_card_fiberwise maps]
    refine (sum_le_sum (g := fun _ => k) (fun r _ =>
      (card_le_card (filter_subset_filter _ (filter_subset ..))).trans (ranks_limited cap i r))).trans ?_
    rw [sum_const,smul_eq_mul]
    refine Nat.mul_le_mul_right _ ?_
    unfold R
    rw [Nat.card_Ico]
    omega
  rw [← sum_subset (filter_subset _ A : T ⊆ A) (by
    intro p hp no
    have h : ¬0 < stock A f m b i p := fun e => no (mem_filter.mpr ⟨hp,e⟩)
    omega)]
  have small (p : P) (_ : p ∈ T) : stock A f m b i p ≤ m := by
    unfold stock tent
    omega
  refine (sum_le_sum small).trans ?_
  rw [sum_const,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ size).trans_eq (by ring)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma stock_le {p : P} (h : i ≤ j) :
    stock A f m b j p ≤ stock A f m b i p + ∑ u ∈ Ico i j, growth A f m b u p := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [sum_Ico_succ_top hj]
    unfold growth
    unfold growth at ih
    omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def tag (A : Finset P) (f : ℕ → P → ℝ) (m b i : ℕ) := clock A f m b i / m^2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma clock_mono (A : Finset P) (f : ℕ → P → ℝ) (m b : ℕ) :
    Monotone (clock A f m b) :=
  fun _ _ hj => sum_le_sum_of_subset (range_mono hj)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma between (mp : 0 < m) (h : i ≤ j) (e : tag A f m b i = tag A f m b j) :
    ∑ u ∈ Ico i j, ∑ p ∈ A, growth A f m b u p ≤ m^2 := by
  have low := Nat.mul_div_le (clock A f m b i) (m^2)
  have high := Nat.lt_mul_div_succ (clock A f m b j) (pow_pos mp 2)
  unfold tag at e
  rw [← e,mul_add,mul_one] at high
  have eq : clock A f m b i + (∑ u ∈ Ico i j, ∑ p ∈ A, growth A f m b u p) =
      clock A f m b j := sum_range_add_sum_Ico _ h
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem distinct_labels (cap : Limited A f k) (mp : 0 < m) (b : ℕ)
    (T : Finset P) (sub : T ⊆ A) (idx : P → ℕ)
    (atRank : ∀ p ∈ T, rank A f (idx p) p / m = b)
    (same : ∀ p ∈ T, ∀ q ∈ T, tag A f m b (idx p) = tag A f m b (idx q)) :
    T.card ≤ (3*k+1)*m := by
  rcases T.eq_empty_or_nonempty with e|t
  · simp [e]
  obtain ⟨p,hp,lo⟩ := T.exists_min_image idx t
  obtain ⟨q,hq,hi⟩ := T.exists_max_image idx t
  have each (r : P) (hr : r ∈ T) : m ≤ stock A f m b (idx p) r +
      ∑ u ∈ Ico (idx p) (idx q), growth A f m b u r := by
    have full : stock A f m b (idx r) r = m := by
      unfold stock
      rw [← atRank r hr]
      exact tent_full mp _
    exact (full.ge.trans (stock_le (lo r hr))).trans (Nat.add_le_add_left
      (sum_le_sum_of_subset (Ico_subset_Ico le_rfl (hi r hr))) _)
  have s := (sum_le_sum each).trans (sum_le_sum_of_subset sub)
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_comm (s := A)] at s
  apply Nat.le_of_mul_le_mul_right _ mp
  exact s.trans ((Nat.add_le_add (initial cap m b _) (between mp (lo q hq)
    (same p hp q hq))).trans_eq (by ring))
end
end OrchardRoots.Sweep
end
section
namespace OrchardRoots.Sweep
open Finset
open scoped Classical
noncomputable section
variable {P : Type} {A : Finset P} {f : ℕ → P → ℝ} {m b k n i j : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Box := ℕ × ℕ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def box (A : Finset P) (f : ℕ → P → ℝ) (m i : ℕ) (p : P) : Box :=
  let a := rank A f i p / m
  (a,tag A f m a i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def boxes (A : Finset P) (f : ℕ → P → ℝ) (m n : ℕ) : Finset Box :=
  (range (A.card/m+1)).biUnion (fun b => (range (tag A f m b n + 1)).image (Prod.mk b))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma used {p : P} (h : i ≤ n) : box A f m i p ∈ boxes A f m n := by
  let a := rank A f i p / m
  refine mem_biUnion.mpr ⟨a,mem_range.mpr (Nat.lt_succ_of_le
    (Nat.div_le_div_right (rank_le A f i p))),mem_image.mpr ⟨tag A f m a i,?_,rfl⟩⟩
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (clock_mono A f m a h)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem boxes_le (mp : 0 < m) (ma : m ≤ A.card) (s : Once f) (n : ℕ) :
    (boxes A f m n).card * m^2 ≤ 5*A.card^2 := by
  let B := range (A.card/m+1)
  have h : (boxes A f m n).card ≤ ∑ b ∈ B, (tag A f m b n + 1) := by
    refine card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le.trans
      (le_of_eq (card_range _))))
  have div : (∑ b ∈ B, tag A f m b n) * m^2 ≤ 3*A.card^2 := by
    rw [mul_comm,mul_sum]
    exact (sum_le_sum (fun b _ => Nat.mul_div_le (clock A f m b n) (m^2))).trans
      (clocks_le mp s A B n)
  have sz : B.card * m ≤ 2*A.card := by
    unfold B
    rw [card_range,add_mul,one_mul,mul_comm _ m]
    have := Nat.mul_div_le A.card m
    omega
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,add_mul]
  have extra : B.card*m^2 ≤ 2*A.card^2 := by
    rw [sq,sq,←mul_assoc,←mul_assoc]
    exact Nat.mul_le_mul sz ma
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def pool (A : Finset P) (f : ℕ → P → ℝ) (m n : ℕ) (x : Box) : Finset P :=
  A.filter fun p => ∃ i, i ≤ n ∧ box A f m i p = x
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma pool_le (cap : Limited A f k) (mp : 0 < m) (n : ℕ) (x : Box) :
    (pool A f m n x).card ≤ (3*k+1)*m := by
  have use (p : P) (h : p ∈ pool A f m n x) : ∃ i, box A f m i p = x := by
    obtain ⟨i,_,e⟩ := (mem_filter.mp h).2
    exact ⟨i,e⟩
  choose! t eq using use
  have l (p : P) (h : p ∈ pool A f m n x) : rank A f (t p) p / m = x.1 :=
    congrArg Prod.fst (eq p h)
  have r (p : P) (h : p ∈ pool A f m n x) : tag A f m x.1 (t p) = x.2 := by
    rw [← l p h]
    exact congrArg Prod.snd (eq p h)
  exact distinct_labels cap mp x.1 _ (filter_subset ..) t l fun p u q v => (r p u).trans (r q v).symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Cover {I : Type} (A : Finset P) (S : Finset I) (H : I → Finset P)
    (k m : ℕ) where
  index : I → Box
  sets : Box → Finset P
  number : (S.image index).card * m^2 ≤ 5*A.card^2
  inside : ∀ b, sets b ⊆ A
  size : ∀ b, (sets b).card ≤ (3*k+1)*m
  all : ∀ a ∈ S, H a ⊆ sets (index a)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem together {I : Type} {S : Finset I} {H : I → Finset P}
    (cap : Limited A f k) (s : Once f) (mp : 0 < m) (ma : m ≤ A.card)
    (good : ∀ a ∈ S, H a ⊆ A ∧ ∃ i, i ≤ n ∧ ∃ p, ∀ q ∈ H a, f i q = f i p)
    [Nonempty P] : Nonempty (Cover A S H k m) := by
  have sel (a : I) (ha : a ∈ S) := (good a ha).2
  choose! i le p eq using sel
  let u := fun a => box A f m (i a) (p a)
  refine ⟨u,pool A f m n,?_,fun _ => filter_subset ..,pool_le cap mp n,?_⟩
  · have sub : S.image u ⊆ boxes A f m n :=
      image_subset_iff.mpr fun _ h => used (le _ h)
    exact (Nat.mul_le_mul_right _ (card_le_card sub)).trans (boxes_le mp ma s n)
  intro a h q hq
  refine mem_filter.mpr ⟨(good a h).1 hq,i a,le a h,?_⟩
  unfold u box
  rw [same_level (eq a h q hq)]
end
end OrchardRoots.Sweep
end
section
namespace OrchardRoots.Cascade
open Finset
open scoped Classical
noncomputable section
open Sweep
variable {P I D J : Type} {A V W : Finset P} {T U E : Finset I} {C : Finset D}
    {p : I → P × P} {c : I → D} {X : D → Finset P} {g : I → J} {i : I} {d : D}
    {m k n s R K H B : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Separate (X : D → Finset P) (B : ℕ) (C : Finset D) :=
  ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (X a ∩ X b).card ≤ B
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Separate.sub (h : Separate X B C) {L : Finset D} (l : L ⊆ C) :
    Separate X B L := fun _ ha _ hb => h _ (l ha) _ (l hb)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Separate.restrict (h : Separate X B C) (A : Finset P) :
    Separate (fun d => A ∩ X d) B C := by
  intro a ha b hb ne
  apply le_trans _ (h a ha b hb ne)
  exact card_le_card fun _ he =>
    mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp he).1).2,(mem_inter.mp (mem_inter.mp he).2).2⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma occupied_sum (h : Separate X B C) :
    (∑ d ∈ C, (X d).card) ≤ (C.biUnion X).card + B * C.card^2 := by
  induction C using Finset.induction_on with
  | empty => simp
  | @insert a C na ih =>
    have old := ih (h.sub (subset_insert ..))
    have sub : X a ∩ C.biUnion X ⊆ C.biUnion fun d => X a ∩ X d := by
      intro x hx
      obtain ⟨hp,hx⟩ := mem_inter.mp hx
      obtain ⟨d,hd,he⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨d,hd,mem_inter.mpr ⟨hp,he⟩⟩
    have small : (X a ∩ C.biUnion X).card ≤ C.card * B := by
      refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
      simpa only [sum_const,smul_eq_mul] using sum_le_sum (s := C) (g := fun _ => B)
        (fun d hd => h a (mem_insert_self ..) _ (mem_insert_of_mem hd) (by rintro rfl;contradiction))
    rw [sum_insert na,biUnion_insert,card_insert_of_notMem na]
    have eq := card_union_add_card_inter (X a) (C.biUnion X)
    have h₀ : B*C.card^2 + C.card * B ≤ B*(C.card+1)^2 := by
      nlinarith only [Nat.zero_le (B*C.card),Nat.zero_le B]
    omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma local_sum (h : Separate X B C) (vol : A.card ≤ K*m) (budget : B*C.card^2 ≤ m) :
    (∑ d ∈ C, (A ∩ X d).card) ≤ (K+1)*m := by
  have he : C.biUnion (fun d => A ∩ X d) ⊆ A := by
    intro p hp
    obtain ⟨d,_,hd⟩ := mem_biUnion.mp hp
    exact (mem_inter.mp hd).1
  refine (occupied_sum (h.restrict A)).trans ?_
  rw [add_mul,one_mul]
  exact Nat.add_le_add ((card_le_card he).trans vol) budget
end
end OrchardRoots.Cascade
end
section
namespace OrchardRoots.Cascade
open Finset
open scoped Classical
noncomputable section
open Sweep
variable {P I D J : Type} {A V W : Finset P} {T U E : Finset I} {C : Finset D}
    {p : I → P × P} {c : I → D} {X : D → Finset P} {g : I → J} {i : I} {d : D}
    {m k n s R K H B : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def onBoth (p : I → P × P) (A : Finset P) (T : Finset I) :=
  ∀ i ∈ T, p i ∈ A ×ˢ A
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Colored (p : I → P × P) (c : I → D) (X : D → Finset P)
    (T : Finset I) (B : ℕ) : Prop where
  inj : Set.InjOn p ↑T
  marks : ∀ i ∈ T, p i ∈ X (c i) ×ˢ X (c i)
  sep : Separate X B (T.image c)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Colored.sub (h : Colored p c X T B) (u : U ⊆ T) : Colored p c X U B :=
  ⟨h.inj.mono (show (↑U : Set I) ⊆ ↑T from u),fun i hi => h.marks i (u hi),h.sep.sub (image_mono c u)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def part (T : Finset I) (g : I → J) (j : J) := T.filter fun i => g i = j
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma all_parts {F : Finset J} (sub : T.image g ⊆ F) :
    T.card = ∑ j ∈ F, (part T g j).card :=
  card_eq_sum_card_fiberwise (show Set.MapsTo g ↑T (↑F : Set J) from
    fun _ hi => sub (mem_image_of_mem _ hi))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma part_le (h : Set.InjOn p ↑T) (v : onBoth p A T) :
    T.card ≤ A.card^2 := by
  have le := card_le_card_of_injOn p (show Set.MapsTo p ↑T (↑(A ×ˢ A) : Set (P × P))
    from fun _ hi => v _ hi) h
  rwa [card_product,←sq] at le
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma color_bound (h : Colored p c X T B) (v : onBoth p A T) (d : D) :
    (part T c d).card ≤ (A ∩ X d).card^2 := by
  refine part_le (h.sub (show part T c d ⊆ T from filter_subset ..)).inj ?_
  intro i hi
  obtain ⟨ht,rfl⟩ := mem_filter.mp hi
  obtain ⟨l,r⟩ := mem_product.mp (h.marks i ht)
  obtain ⟨a,b⟩ := mem_product.mp (v i ht)
  exact mem_product.mpr ⟨mem_inter.mpr ⟨a,l⟩,mem_inter.mpr ⟨b,r⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma all_small (h : Colored p c X T B) (v : onBoth p A T)
    (vol : A.card ≤ K*m) (budget : B*(T.image c).card^2 ≤ m)
    (cap : ∀ d ∈ T.image c, s*(A ∩ X d).card ≤ H) :
    s*T.card ≤ H*((K+1)*m) := by
  rw [all_parts (g := c) Subset.rfl,mul_sum]
  refine le_trans ?_ (Nat.mul_le_mul_left _ (local_sum h.sep vol budget))
  rw [mul_sum]
  refine sum_le_sum fun d hd => (Nat.mul_le_mul_left _ (color_bound h v d)).trans ?_
  rw [sq,← mul_assoc]
  exact Nat.mul_le_mul_right _ (cap d hd)
end
end OrchardRoots.Cascade
end
section
namespace OrchardRoots.Cascade
open Finset
open scoped Classical
noncomputable section
open Sweep
variable {P I D J : Type} {A V W : Finset P} {T U E : Finset I} {C : Finset D}
    {p : I → P × P} {c : I → D} {X : D → Finset P} {g : I → J} {i : I} {d : D}
    {m k n s R K H B : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma prune_local (h : Colored p c X T B) (v : onBoth p A T)
    (vol : A.card ≤ K*m) (mp : 0 < m) (budget : B*(T.image c).card^2 ≤ m) (s : ℕ) :
    ∃ U ⊆ T, (U.image c).card ≤ (K+1)*s ∧ s*T.card ≤ s*U.card+(K+1)*m^2 := by
  let ok := fun i => m ≤ s*(A ∩ X (c i)).card
  let U := T.filter ok
  let W := T.filter fun i => ¬ok i
  have ut : U ⊆ T := filter_subset ..
  have wt : W ⊆ T := filter_subset ..
  have uc : U.image c ⊆ T.image c := image_mono c ut
  have wc : W.image c ⊆ T.image c := image_mono c wt
  refine ⟨U,ut,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ mp
    calc
      _ = ∑ _d ∈ U.image c, m := by simp
      _ ≤ ∑ d ∈ U.image c, s*(A ∩ X d).card := by
        refine sum_le_sum fun d hd => ?_
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
        exact (mem_filter.mp hi).2
      _ ≤ s*((K+1)*m) := by
        rw [←mul_sum]
        exact Nat.mul_le_mul_left _ (local_sum (h.sep.sub uc) vol (le_trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_le_card uc) _)) budget))
      _ = _ := by ring
  have e : U.card + W.card = T.card := card_filter_add_card_filter_not ..
  have z : s*W.card ≤ m*((K+1)*m) := by
    refine all_small (h.sub wt) (fun _ hi => v _ (wt hi)) vol (le_trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_le_card wc) _)) budget) ?_
    intro d hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    exact le_of_not_ge (mem_filter.mp hi).2
  rw [←e,mul_add]
  exact Nat.add_le_add_left (z.trans_eq (by ring)) _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem local_step (h : Colored p c X T B) (v : onBoth p A T)
    (vol : A.card ≤ K*m) (mp : 0 < m) (budget : B*s^4 ≤ m) :
    ∃ U ⊆ T, (U.image c).card ≤ (K+1)*s ∧
      s^2*T.card ≤ s^2*U.card+(K+1)*s*m^2+K^2*m^2*(T.image c).card := by
  by_cases small : (T.image c).card ≤ s^2
  · have b : B*(T.image c).card^2 ≤ m := by
      refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small 2)).trans ?_
      rwa [← pow_mul]
    obtain ⟨U,ut,l,j⟩ := prune_local h v vol mp b s
    refine ⟨U,ut,l,le_trans ?_ (Nat.le_add_right ..)⟩
    exact (show s^2*T.card = s*(s*T.card) by ring).le.trans
      ((Nat.mul_le_mul_left _ j).trans_eq (by ring))
  refine ⟨∅,empty_subset _,by simp,le_trans ?_ (Nat.le_add_left ..)⟩
  rw [mul_comm (s^2)]
  exact Nat.mul_le_mul (((part_le h.inj v).trans (Nat.pow_le_pow_left vol 2)).trans_eq
    (mul_pow ..)) (le_of_not_ge small)
end
end OrchardRoots.Cascade
end
section
namespace OrchardRoots.Cascade
open Finset
open scoped Classical
noncomputable section
open Sweep
variable {P I D J : Type} {A V W : Finset P} {T U E : Finset I} {C : Finset D}
    {p : I → P × P} {c : I → D} {X : D → Finset P} {g : I → J} {i : I} {d : D}
    {m k n s R K H B : ℕ}
variable {f : ℕ → P → ℝ} {t : I → ℕ} {x : I → P} {a : Box}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def stamp (A : Finset P) (f : ℕ → P → ℝ) (t : I → ℕ) (x : I → P) (m : ℕ) (i : I) :=
  box A f m (t i) (x i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def imprint (A : Finset P) (f : ℕ → P → ℝ) (t : I → ℕ) (x : I → P) (m : ℕ) (i : I) :=
  (stamp A f t x m i, stamp A f t x (16*m) i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def labelCode (a : Box × Box) : Box := (a.1.1,a.1.2 + a.2.2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma imprint_band (i : I) :
    (stamp A f t x (16*m) i).1 = (stamp A f t x m i).1 / 16 := by
  dsimp [stamp,Sweep.box]
  rw [Nat.div_div_eq_div_mul,mul_comm m]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma same_band {i j : I} (h : t i ≤ t j)
    (he : (stamp A f t x m i).1 = (stamp A f t x m j).1) :
    (stamp A f t x m i).2 ≤ (stamp A f t x m j).2 := by
  change tag A f m (rank A f (t i) (x i) / m) (t i) ≤ tag A f m (rank A f (t j) (x j) / m) (t j)
  change rank A f (t i) (x i) / m = rank A f (t j) (x j) / m at he
  rw [he]
  exact Nat.div_le_div_right (clock_mono A f m _ h)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma code_unique :
    Set.InjOn labelCode (↑(T.image (imprint A f t x m)) : Set (Box × Box)) := by
  intro a ha b hb e
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  obtain ⟨ba,eq⟩ := Prod.mk.inj e
  dsimp only [imprint] at ba eq ⊢
  have bb : (stamp A f t x (16*m) i).1 = (stamp A f t x (16*m) j).1 := by
    rw [imprint_band,imprint_band,show (stamp A f t x m i).1 = _ from ba]
  rcases le_total (t i) (t j) with h|h
  · have l := same_band h ba
    have r := same_band h bb
    exact Prod.ext (Prod.ext ba (by dsimp; omega)) (Prod.ext bb (by dsimp;omega))
  have l := same_band h ba.symm
  have r := same_band h bb.symm
  exact Prod.ext (Prod.ext ba (by dsimp;omega)) (Prod.ext bb (by dsimp;omega))
end
end OrchardRoots.Cascade
end
section
namespace OrchardRoots.Cascade
open Finset
open scoped Classical
noncomputable section
open Sweep
variable {P I D J : Type} {A V W : Finset P} {T U E : Finset I} {C : Finset D}
    {p : I → P × P} {c : I → D} {X : D → Finset P} {g : I → J} {i : I} {d : D}
    {m k n s R K H B : ℕ}
variable {f : ℕ → P → ℝ} {t : I → ℕ} {x : I → P} {a : Box}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def extra {n : ℕ} (A : Finset P) (f : ℕ → P → ℝ) (m : ℕ) (z : ℕ × Box) : Box :=
  let b := z.2.1 * 16 + z.1
  (b,tag A f m b n + z.2.2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def catalog (A : Finset P) (f : ℕ → P → ℝ) (m n : ℕ) : Finset Box :=
  boxes A f m n ∪ ((range 16) ×ˢ boxes A f (16*m) n).image (extra (n := n) A f m)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma in_catalog (a : Box × Box) (h : a.2.1 = a.1.1 / 16)
    (l : a.1 ∈ boxes A f m n) (r : a.2 ∈ boxes A f (16*m) n) :
    labelCode a ∈ catalog A f m n := by
  have in_box {b : Box} {u : ℕ} (g : b ∈ boxes A f u n) :
      b.1 ∈ range (A.card/u+1) ∧ b.2 ≤ tag A f u b.1 n := by
    obtain ⟨v,hv,w⟩ := mem_biUnion.mp g
    obtain ⟨j,hj,rfl⟩ := mem_image.mp w
    exact ⟨hv,Nat.le_of_lt_succ (mem_range.mp hj)⟩
  have left := in_box l
  have right := in_box r
  apply mem_union.mpr
  by_cases small : a.1.2 + a.2.2 ≤ tag A f m a.1.1 n
  · exact .inl (mem_biUnion.mpr ⟨_,left.1,mem_image.mpr ⟨_,mem_range.mpr
      (Nat.lt_succ_of_le small),rfl⟩⟩)
  let w := a.1.2 + a.2.2 - tag A f m a.1.1 n
  have hw : w ≤ tag A f (16*m) a.2.1 n := by unfold w;omega
  refine .inr (mem_image.mpr ⟨(a.1.1 % 16,a.2.1,w),mem_product.mpr
    ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),mem_biUnion.mpr
      ⟨_,right.1,mem_image.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le hw),rfl⟩⟩⟩,?_⟩)
  dsimp [extra,labelCode]
  rw [show a.2.1*16+a.1.1 % 16 = a.1.1 by omega]
  unfold w
  congr 1
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma catalog_le (mp : 0 < m) (ma : 16*m ≤ A.card) (w : Once f) :
    (catalog A f m n).card * (16*m)^2 ≤ 1360 * A.card^2 := by
  refine (Nat.mul_le_mul_right _ ((card_union_le ..).trans
    (Nat.add_le_add_left card_image_le _))).trans ?_
  rw [card_product,card_range,add_mul]
  have l := boxes_le mp (by omega : m ≤ A.card) w n
  have r := boxes_le (by omega : 0 < 16*m) ma w n
  rw [mul_pow 16 m 2,← mul_assoc, mul_right_comm _ (16^2),mul_assoc 16]
  rw [←mul_pow]
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem overlay (mp : 0 < m) (ma : 16*m ≤ A.card) (w : Once f)
    (ht : ∀ i ∈ T, t i ≤ n) (x : I → P) :
    (T.image (imprint A f t x m)).card * (16*m)^2 ≤ 1360 * A.card^2 := by
  refine le_trans ?_ (catalog_le (n := n) mp ma w)
  apply Nat.mul_le_mul_right
  refine card_le_card_of_injOn labelCode ?_ code_unique
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  exact in_catalog _ (imprint_band _) (used (ht i hi)) (used (ht i hi))
end
end OrchardRoots.Cascade
end
section
namespace OrchardRoots.Cascade
open Finset
open scoped Classical
noncomputable section
open Sweep
variable {P I D J : Type} {A V W : Finset P} {T U E : Finset I} {C : Finset D}
    {p : I → P × P} {c : I → D} {X : D → Finset P} {g : I → J} {i : I} {d : D}
    {m k n s R K H B : ℕ}
variable {f : ℕ → P → ℝ} {t : I → ℕ} {x : I → P} {a : Box}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def cell (T : Finset I) (v : I → Box) (a : Box) := T.filter fun i => v i = a
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def palette (T : Finset I) (c : I → D) (g : I → Box) (a : Box) :=
  (cell T g a).image c
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Few (T : Finset I) (c : I → D) (g : I → Box) (H : ℕ) :=
  ∀ a : Box, (palette T c g a).card ≤ H
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma palette_sum {u v : I → Box} (h : Few T c u H) :
    (∑ a ∈ T.image v, (palette T c v a).card) ≤
      (T.image fun i => (u i,v i)).card * H := by
  let L := T.image fun i => (u i,v i)
  have sub : Set.MapsTo Prod.snd (↑L : Set (Box × Box)) (↑(T.image v) : Set Box) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact mem_image_of_mem _ hi
  have eq : L.card = ∑ a ∈ T.image v, (cell L Prod.snd a).card :=
    card_eq_sum_card_fiberwise (f := Prod.snd) sub
  rw [eq,sum_mul]
  apply sum_le_sum
  intro a _
  have inc : palette T c v a ⊆ (cell L Prod.snd a).biUnion fun b => palette T c u b.1 := by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    obtain ⟨ht,rfl⟩ := mem_filter.mp hi
    refine mem_biUnion.mpr ⟨(u i,v i),mem_filter.mpr ⟨mem_image_of_mem
      (fun i => (u i,v i)) ht,rfl⟩,mem_image_of_mem _ (mem_filter.mpr ⟨ht,rfl⟩)⟩
  refine (card_le_card inc).trans (card_biUnion_le.trans ?_)
  simpa only [sum_const,smul_eq_mul] using sum_le_sum (s := cell L Prod.snd a)
    (g := fun _ => H) (f := fun b => (palette T c u b.1).card) (fun b _ => h b.1)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem palette_overlay (mp : 0 < m) (ma : 16*m ≤ A.card) (w : Once f)
    (ht : ∀ i ∈ T, t i ≤ n) (h : Few T c (stamp A f t x m) H) :
    (∑ a ∈ T.image (stamp A f t x (16*m)), (palette T c (stamp A f t x (16*m)) a).card)
      * (16*m)^2 ≤ 1360 * A.card^2 * H := by
  refine (Nat.mul_le_mul_right _ (palette_sum h)).trans ?_
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ (overlay mp ma w ht x)
end
end OrchardRoots.Cascade
end
section
namespace OrchardRoots.Cascade
open Finset
open scoped Classical
noncomputable section
open Sweep
variable {P I D J : Type} {A V W : Finset P} {T U E : Finset I} {C : Finset D}
    {p : I → P × P} {c : I → D} {X : D → Finset P} {g : I → J} {i : I} {d : D}
    {m k n s R K H B : ℕ}
variable {f : ℕ → P → ℝ} {t : I → ℕ} {x : I → P} {a : Box}
variable {v : I → Box}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma in_cell (hi : i ∈ cell T v a) : i ∈ T := (mem_filter.mp hi).1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma each_cell (U : Box → Finset I) (sub : ∀ a, U a ⊆ cell T v a) :
    ∃ W ⊆ T, ∀ a, cell W v a = U a := by
  refine ⟨T.filter fun i => i ∈ U (v i),filter_subset ..,?_⟩
  intro a
  ext i
  constructor
  · intro hi
    obtain ⟨ht,he⟩ := mem_filter.mp hi
    exact he ▸ (mem_filter.mp ht).2
  intro hi
  obtain ⟨ht,he⟩ := mem_filter.mp (sub _ hi)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨ht,by rwa [he]⟩,he⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma total_in (v : I → Box) (u : U ⊆ T) :
    U.card = ∑ a ∈ T.image v, (cell U v a).card :=
  card_eq_sum_card_fiberwise (show Set.MapsTo v ↑U (↑(T.image v) : Set Box) from
    fun _ hi => mem_image_of_mem _ (u hi))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem batch (h : Colored p c X T B) (v : I → Box)
    (stock : ∀ a, ∃ A : Finset P, A.card ≤ K*m ∧ onBoth p A (cell T v a))
    (mp : 0 < m) (budget : B*s^4 ≤ m) :
    ∃ U ⊆ T, Few U c v ((K+1)*s) ∧
      s^2*T.card ≤ s^2*U.card + (T.image v).card*((K+1)*s*m^2) +
        K^2*m^2*(∑ a ∈ T.image v, (palette T c v a).card) := by
  choose A vol data using stock
  have ex (a : Box) := local_step
    (h.sub (show cell T v a ⊆ T from filter_subset ..)) (data a) (vol a) mp budget
  choose L sub col cost using ex
  obtain ⟨U,ut,eq⟩ := each_cell L sub
  refine ⟨U,ut,fun a => ?_,?_⟩
  · unfold palette
    rw [eq]
    exact col a
  have z := sum_le_sum (s := T.image v) fun a _ => cost a
  simp only [←eq,sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at z
  rw [total_in v (Subset.refl T),total_in v ut]
  rw [mul_left_comm ((K+1)*s) (T.image v).card] at z
  exact z
end
end OrchardRoots.Cascade
end
section
namespace OrchardRoots.Cascade
open Finset
open scoped Classical
noncomputable section
open Sweep
variable {P I D J : Type} {A V W : Finset P} {T U E : Finset I} {C : Finset D}
    {p : I → P × P} {c : I → D} {X : D → Finset P} {g : I → J} {i : I} {d : D}
    {m k n s R K H B : ℕ}
variable {f : ℕ → P → ℝ} {t : I → ℕ} {x : I → P} {a : Box}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Run (A : Finset P) (f : ℕ → P → ℝ) (t : I → ℕ) (x : I → P)
    (p : I → P × P) (T : Finset I) (k n : ℕ) : Prop where
  once : Once f
  lim : Limited A f k
  ends : ∀ i ∈ T, t i ≤ n
  pair : onBoth p A T
  first : ∀ i ∈ T, f (t i) (p i).1 = f (t i) (x i)
  second : ∀ i ∈ T, f (t i) (p i).2 = f (t i) (x i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Run.sub (w : Run A f t x p T k n) (u : U ⊆ T) :
    Run A f t x p U k n :=
  ⟨w.once,w.lim,fun i h => w.ends i (u h),fun i h => w.pair i (u h),
    fun i h => w.first i (u h),fun i h => w.second i (u h)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Run.number (w : Run A f t x p T k n) (mp : 0 < m) (ma : m ≤ A.card) :
    (T.image (stamp A f t x m)).card * m^2 ≤ 5*A.card^2 := by
  have sub : T.image (stamp A f t x m) ⊆ boxes A f m n :=
    image_subset_iff.mpr fun _ h => used (w.ends _ h)
  exact (Nat.mul_le_mul_right _ (card_le_card sub)).trans (boxes_le mp ma w.once n)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Run.stock (w : Run A f t x p T k n) (mp : 0 < m) (a : Box) :
    ∃ V : Finset P, V.card ≤ (3*k+1)*m ∧ onBoth p V (cell T (stamp A f t x m) a) := by
  refine ⟨pool A f m n a,pool_le w.lim mp n a,?_⟩
  intro i hi
  obtain ⟨ht,he⟩ := mem_filter.mp hi
  have present (q : P) (hq : q ∈ A) (eq : f (t i) q = f (t i) (x i)) :
      q ∈ pool A f m n a := by
    refine mem_filter.mpr ⟨hq,t i,w.ends i ht,?_⟩
    unfold Sweep.box
    rw [same_level eq]
    exact he
  obtain ⟨l,r⟩ := mem_product.mp (w.pair i ht)
  exact mem_product.mpr ⟨present _ l (w.first i ht),present _ r (w.second i ht)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def bill (k : ℕ) := 5*(3*k+2) + 1360*(3*k+1)^2*(3*k+2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma charge_step {a b u v r : ℕ} (sp : 0 < s)
    (h : (2*s)^2*a ≤ (2*s)^2*b + u*((K+1)*(2*s)*m^2) + K^2*m^2*v)
    (l : u*m^2 ≤ 5*r) (q : v*m^2 ≤ 1360*r*((K+1)*s)) :
    2*s*a ≤ 2*s*b + (5*(K+1) + 1360*K^2*(K+1))*r := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2*s)
  rw [←mul_assoc,←sq]
  refine h.trans ?_
  have a₁ : u*((K+1)*(2*s)*m^2) ≤ 5*r*((K+1)*(2*s)) := by
    rw [mul_comm _ (m^2),←mul_assoc]
    exact Nat.mul_le_mul_right _ l
  have a₂ : K^2*m^2*v ≤ K^2*(1360*r*((K+1)*s)) := by
    rw [mul_assoc,mul_comm (m^2)]
    exact Nat.mul_le_mul_left _ q
  refine (Nat.add_le_add (Nat.add_le_add_left a₁ _) a₂).trans ?_
  nlinarith only [Nat.zero_le (1360*K^2*r*(K+1)*s)]
end
end OrchardRoots.Cascade
end
section
namespace OrchardRoots.Cascade
open Finset
open scoped Classical
noncomputable section
open Sweep
variable {P I D J : Type} {A V W : Finset P} {T U E : Finset I} {C : Finset D}
    {p : I → P × P} {c : I → D} {X : D → Finset P} {g : I → J} {i : I} {d : D}
    {m k n s R K H B : ℕ}
variable {f : ℕ → P → ℝ} {t : I → ℕ} {x : I → P} {a : Box}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Rare (X : D → Finset P) (c : I → D) (A : Finset P) (T : Finset I) (H : ℕ) :=
  ∀ d ∈ T.image c, (A ∩ X d).card ≤ H
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Rare.sub (r : Rare X c A T H) (u : U ⊆ T) : Rare X c A U H :=
  fun _ h => r _ (image_mono _ u h)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem move (w : Run A f t x p T k n) (h : Colored p c X T B)
    (mp : 0 < m) (ma : 16*m ≤ A.card) (sp : 0 < s) (cost : B*s^4 ≤ m)
    (few : Few T c (stamp A f t x m) ((3*k+2)*s)) :
    ∃ U ⊆ T, Few U c (stamp A f t x (16*m)) ((3*k+2)*(2*s)) ∧
      2*s*T.card ≤ 2*s*U.card + bill k*A.card^2 := by
  have bp : 0 < 16*m := by positivity
  have budget : B*(2*s)^4 ≤ 16*m :=
    (show B*(2*s)^4 = 16*(B*s^4) by ring).le.trans (Nat.mul_le_mul_left 16 cost)
  obtain ⟨U,ut,few',loss⟩ := batch h _ (w.stock bp) bp budget
  refine ⟨U,ut,few',?_⟩
  exact charge_step sp loss (w.number bp ma) (palette_overlay mp ma w.once w.ends few)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma last_block (w : Run A f t x p T k n) (h : Colored p c X T B)
    (r : Rare X c A T H) (mp : 0 < m) (sp : 3*k+2 ≤ s) (cost : B*s^4 ≤ m)
    (few : Few T c (stamp A f t x m) ((3*k+2)*s)) (a : Box) :
    (cell T (stamp A f t x m) a).card ≤ H*((3*k+2)*m) := by
  let W := cell T (stamp A f t x m) a
  have sub : W ⊆ T := filter_subset ..
  have budget : B*(W.image c).card^2 ≤ m := by
    have e : (W.image c).card ≤ s^2 := (few a).trans
      ((Nat.mul_le_mul_right _ sp).trans_eq (sq s).symm)
    exact (Nat.mul_le_mul_left B (Nat.pow_le_pow_left e 2)).trans ((by ring :
      B*(s^2)^2 = B*s^4).le.trans cost)
  have cap := w.lim
  let V := pool A f m n a
  have pairs : onBoth p V W := by
    intro i hi
    obtain ⟨ht,he⟩ := mem_filter.mp hi
    have present (q : P) (hq : q ∈ A) (eq : f (t i) q = f (t i) (x i)) : q ∈ V := by
      refine mem_filter.mpr ⟨hq,t i,w.ends i ht,?_⟩
      unfold Sweep.box
      rw [same_level eq]
      exact he
    obtain ⟨l,b⟩ := mem_product.mp (w.pair i ht)
    exact mem_product.mpr ⟨present _ l (w.first i ht),present _ b (w.second i ht)⟩
  rw [← one_mul (cell T _ a).card]
  refine all_small (h.sub sub) pairs (pool_le cap mp n a) budget ?_
  intro d hd
  rw [one_mul]
  refine le_trans (card_le_card ?_) ((r.sub sub) d hd)
  exact fun i hi => mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp hi).1).1,(mem_inter.mp hi).2⟩
end
end OrchardRoots.Cascade
end
section
namespace OrchardRoots.Cascade
open Finset
open scoped Classical
noncomputable section
open Sweep
variable {P I D J : Type} {A V W : Finset P} {T U E : Finset I} {C : Finset D}
    {p : I → P × P} {c : I → D} {X : D → Finset P} {g : I → J} {i : I} {d : D}
    {m k n s R K H B : ℕ}
variable {f : ℕ → P → ℝ} {t : I → ℕ} {x : I → P} {a : Box}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma top_scale (w : Run A f t x p T k n) (h : Colored p c X T B)
    (r : Rare X c A T H) (mp : 0 < m) (ma : m ≤ A.card)
    (top : A.card ≤ 16*m) (sp : 3*k+2 ≤ s) (cost : B*s^4 ≤ m)
    (few : Few T c (stamp A f t x m) ((3*k+2)*s)) :
    T.card ≤ 80*(3*k+2)*H*A.card := by
  let u := stamp A f t x m
  have count : T.card ≤ (T.image u).card * (H*((3*k+2)*m)) := by
    rw [total_in u (Subset.refl T)]
    simpa only [sum_const,smul_eq_mul] using
      sum_le_sum (s := T.image u) (fun a _ => last_block w h r mp sp cost few a)
  apply Nat.le_of_mul_le_mul_right _ mp
  calc
    _ ≤ ((T.image u).card*m^2) * (H*(3*k+2)) := (Nat.mul_le_mul_right m count).trans_eq (by ring)
    _ ≤ 5*A.card^2*(H*(3*k+2)) := Nat.mul_le_mul_right _ (w.number mp ma)
    _ ≤ 5*(A.card*(16*m))*(H*(3*k+2)) := by rw [sq]; gcongr
    _ = _ := by ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem capture_bound {T : Finset I} {m s : ℕ} (w : Run A f t x p T k n) (h : Colored p c X T B)
    (r : Rare X c A T H) (mp : 0 < m) (ma : m ≤ A.card)
    (sp : 3*k+2 ≤ s) (cost : B*s^4 ≤ m)
    (few : Few T c (stamp A f t x m) ((3*k+2)*s)) :
    s*T.card ≤ bill k*A.card^2 + s*(80*(3*k+2)*H*A.card) := by
  by_cases out : 16*m ≤ A.card
  · obtain ⟨U,ut,few',step⟩ := move w h mp out (by omega : 0 < s) cost few
    have budget : B*(2*s)^4 ≤ 16*m :=
      (show B*(2*s)^4 = 16*(B*s^4) by ring).le.trans (Nat.mul_le_mul_left 16 cost)
    have rc := capture_bound (w.sub ut) (h.sub ut) (r.sub ut) (by positivity : 0 < 16*m)
      out (by omega : 3*k+2 ≤ 2*s) budget few'
    rw [mul_assoc 2 s,mul_assoc 2 s] at step
    rw [mul_assoc 2 s,mul_assoc 2 s] at rc
    omega
  exact (Nat.mul_le_mul_left _ (top_scale w h r mp ma (le_of_not_ge out) sp cost few)).trans
    (Nat.le_add_left ..)
termination_by A.card-m
decreasing_by omega
end
end OrchardRoots.Cascade
end
section
namespace OrchardRoots.Cascade
open Finset
open scoped Classical
noncomputable section
open Sweep
variable {P I D J : Type} {A V W : Finset P} {T U E : Finset I} {C : Finset D}
    {p : I → P × P} {c : I → D} {X : D → Finset P} {g : I → J} {i : I} {d : D}
    {m k n s R K H B : ℕ}
variable {f : ℕ → P → ℝ} {t : I → ℕ} {x : I → P} {a : Box}
variable {L : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def cutoff (k R L : ℕ) := 2*bill k*R + (3*k+2) + L
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def reach (k R : ℕ) := 160*(3*k+2)*R
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def missed (A : Finset P) (T : Finset I) (c : I → D) (X : D → Finset P) (r : ℕ) :=
  T.filter fun i => r * (A ∩ X (c i)).card ≤ A.card
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Few.sub {g : I → Box} (h : Few T c g L) (u : U ⊆ T) : Few U c g L := by
  intro a
  exact (card_le_card (image_mono c (show cell U g a ⊆ cell T g a from filter_subset_filter _ u))).trans (h a)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem discard (w : Run A f t x p T k n) (h : Colored p c X T B)
    (mp : 0 < m) (ma : m ≤ A.card) (rp : 0 < R)
    (cost : B*(cutoff k R L)^4 ≤ m) (few : Few T c (stamp A f t x m) L) :
    R*(missed A T c X (reach k R)).card ≤ A.card^2 := by
  let s := cutoff k R L
  let U := missed A T c X (reach k R)
  have u : U ⊆ T := filter_subset ..
  have sp : 3*k+2 ≤ s := by unfold s cutoff; omega
  have step : 2*bill k*R ≤ s := by unfold s cutoff;omega
  have fs : Few U c (stamp A f t x m) ((3*k+2)*s) := by
    intro a
    exact (few.sub u a).trans ((show L ≤ s by unfold s cutoff;omega).trans
      (Nat.le_mul_of_pos_left _ (by omega)))
  have rd : 0 < reach k R := by unfold reach; positivity
  let H := A.card / reach k R
  have ra : Rare X c A U H := by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    apply (Nat.le_div_iff_mul_le rd).mpr
    rw [mul_comm]
    exact (mem_filter.mp hi).2
  have bd := capture_bound (w.sub u) (h.sub u) ra mp ma sp cost fs
  have small : reach k R * H ≤ A.card := Nat.mul_div_le _ _
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*s)
  calc
    _ = 2*R*(s*U.card) := by ring
    _ ≤ 2*R*(bill k*A.card^2+s*(80*(3*k+2)*H*A.card)) := Nat.mul_le_mul_left _ bd
    _ = 2*bill k*R*A.card^2 + s*(reach k R*H)*A.card := by unfold reach;ring
    _ ≤ s*A.card^2 + s*A.card*A.card :=
      Nat.add_le_add (Nat.mul_le_mul_right _ step)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ small))
    _ = _ := by ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem dense (w : Run A f t x p T k n) (h : Colored p c X T B)
    (mp : 0 < m) (ma : m ≤ A.card) (rp : 0 < R)
    (cost : B*(cutoff k R L)^4 ≤ m) (few : Few T c (stamp A f t x m) L)
    (mass : A.card^2 < R*T.card) :
    ∃ d ∈ T.image c, A.card < reach k R * (A ∩ X d).card := by
  by_contra! no
  have e : missed A T c X (reach k R) = T :=
    filter_eq_self.mpr fun _ h => no _ (mem_image_of_mem c h)
  have q := discard w h mp ma rp cost few
  rw [e] at q
  exact mass.not_ge q
end
end OrchardRoots.Cascade
end
section
namespace OrchardRoots.Motion
open TrivSqZeroExt MvPolynomial
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma field_smooth (K L : Type*) [Field K] [CharZero K] [Field L] [Algebra K L] :
    Algebra.FormallySmooth K L := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K L
  have := hs.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
open scoped IntermediateField.algebraAdjoinAdjoin in
lemma smooth_adjoin (K : Type*) [Field K] [CharZero K] [Algebra K L] (s : Set L) :
    Algebra.FormallySmooth (Algebra.adjoin K s) L := by
  have : Algebra.FormallySmooth (Algebra.adjoin K s) (IntermediateField.adjoin K s) :=
    .of_isLocalization (nonZeroDivisors _)
  have := field_smooth (IntermediateField.adjoin K s) L
  exact Algebra.FormallySmooth.comp _ (IntermediateField.adjoin K s) _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Dual (T : Type*) := TrivSqZeroExt T T
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma extend_dual {B : Type*} [CommRing B] [Algebra B L] [Algebra.FormallySmooth B L]
    (g : B →+* Dual L) (hg : ∀ x, (g x).fst = algebraMap B L x) :
    ∃ f : L →+* Dual L, (∀ x, (f x).fst = x) ∧
      ∀ x, f (algebraMap B L x) = g x := by
  let : Algebra B (Dual L) := g.toAlgebra
  let π : Dual L →ₐ[B] L :=
    { (fstHom L L L).toRingHom with
      commutes' := hg }
  have hp : Function.Surjective π := fun x => ⟨(x,0),rfl⟩
  have hn : IsNilpotent (RingHom.ker (π : Dual L →+* L)) :=
    ⟨2,kerIdeal_sq L L⟩
  let F := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id B L) π hp hn
  exact ⟨F.toRingHom,fun x => Algebra.FormallySmooth.liftOfSurjective_apply
    (AlgHom.id B L) π hp hn x, F.commutes⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem free_motion {ι : Type*} {x : ι → L} (h : AlgebraicIndependent K x)
    (v : ι → L) :
    ∃ f : L →+* Dual L, (∀ y, (f y).fst = y) ∧
      (∀ a : K, (f (algebraMap K L a)).snd = 0) ∧ ∀ i, (f (x i)).snd = v i := by
  let u : ι → Dual L := fun i => (x i,v i)
  let g := (aeval (R := K) u).comp h.aevalEquiv.symm.toAlgHom
  have e : (fstHom K L L).comp (aeval u) = (aeval (R := K) x) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    rfl
  have tr : ∀ a, (g.toRingHom a).fst = algebraMap (Algebra.adjoin K (Set.range x)) L a := by
    intro a
    obtain ⟨p,rfl⟩ := h.aevalEquiv.surjective a
    change ((fstHom K L L).comp (aeval u)) (h.aevalEquiv.symm (h.aevalEquiv p)) = _
    rw [AlgEquiv.symm_apply_apply,e]
    exact (h.aevalEquiv_apply_coe p).symm
  have := smooth_adjoin K (Set.range x)
  obtain ⟨f,hf,ef⟩ := extend_dual g.toRingHom tr
  refine ⟨f,hf,?_,?_⟩
  · intro a
    have eq := ef (algebraMap K _ a)
    rw [← IsScalarTower.algebraMap_apply] at eq
    rw [eq]
    change (g _).snd = 0
    rw [g.commutes]
    rfl
  · intro i
    have eq := ef (h.aevalEquiv (X i))
    change f (↑(h.aevalEquiv (X i))) = aeval u (h.aevalEquiv.symm (h.aevalEquiv (X i))) at eq
    rw [h.aevalEquiv_apply_coe,aeval_X,AlgEquiv.symm_apply_apply,aeval_X] at eq
    rw [eq]
    rfl
end
end OrchardRoots.Motion
end
section

end
end
