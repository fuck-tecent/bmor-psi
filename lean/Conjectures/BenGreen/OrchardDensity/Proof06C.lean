import Conjectures.BenGreen.OrchardDensity.Proof06B

noncomputable section
section
section SourceFiniteRaw
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Rooted
variable {L a δ : ℝ} {S : Patches L a δ} (B : Rooted S)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem negligible {q p u : B.Node} (hp : ¬ B.controlled q p)
    (hu : B.controlled q u) :
    Tendsto (B.rawView (B.rawScale p) u) U (𝓝 0) := by
  have hne : p ≠ B.center := by rintro rfl; exact hp (B.center_controlled q)
  obtain ⟨C,hC,h⟩ := hu
  apply tendsto_of_l1
  intro ε hε
  have hlt : ∀ᶠ n in U, ¬ B.rawSize p n ≤ C / ε * B.rawSize q n :=
    Ultrafilter.eventually_not.mpr (fun he => hp ⟨_,div_pos hC hε,he⟩)
  filter_upwards [h,hlt,B.rawScale_eq hne] with n hu hn he
  rw [sub_zero,B.raw_norm _ (B.rawScale_pos p n),div_le_iff₀ (B.rawScale_pos p n),he]
  apply le_trans hu
  rw [← mul_div_right_comm, not_le, div_lt_iff₀ hε] at hn
  exact hn.le.trans_eq (mul_comm _ _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem controlled_intersection {q u v p : B.Node} {i j : Fin 3} (hij : i ≠ j)
    (hi : B.atRole u i = B.atRole p i) (hj : B.atRole v j = B.atRole p j)
    (hu : B.controlled q u) (hv : B.controlled q v) : B.controlled q p := by
  by_contra hp
  have hne : p ≠ B.center := by rintro rfl; exact hp (B.center_controlled q)
  have he := B.direction_limit hne
  have hx := B.raw_incidence (B.rawScale_pos p) (B.rawScale_zero hne) (B.negligible hp hu) he hi
  have hy := B.raw_incidence (B.rawScale_pos p) (B.rawScale_zero hne) (B.negligible hp hv) he hj
  simp only [Prod.fst_zero,Prod.snd_zero,sub_zero] at hx hy
  have hs : B.slope (B.atRole u i) ≠ B.slope (B.atRole v j) := by
    have hh : a ≤ |B.slope (B.atRole u i) - B.slope (B.atRole v j)| :=
      B.cross (i := (u,i)) (j := (v,j)) hij
    exact sub_ne_zero.mp (abs_pos.mp ((S.patch 0).pos.trans_le hh))
  have hz : (B.direction p).1 = 0 := by
    by_contra he
    exact hs (mul_right_cancel₀ he (hx.symm.trans hy))
  apply B.direction_ne hne
  exact Prod.ext hz (by rw [hx,hz,mul_zero]; rfl)
end Rooted
end OrchardTriple.FiniteRank
end
end SourceFiniteRaw
section SourceFiniteDrawing
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Rooted
variable {L a δ : ℝ} {S : Patches L a δ} (B : Rooted S)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem local_control (W : Finset B.Node) {d : B.Node} (hd : d ≠ B.center) :
    ∃ q, q ≠ B.center ∧ ∀ x ∈ W, B.controlled q x := by
  let V := insert d W
  have hn : V.Nonempty := ⟨d,mem_insert_self _ _⟩
  choose p hp hu using fun n => V.exists_max_image (fun x => B.rawSize x n) hn
  obtain ⟨q,hq⟩ := stabilize p (.of_forall hp)
  have he (x) (hx : x ∈ V) : ∀ᶠ n in U, B.rawSize x n ≤ B.rawSize q n := by
    filter_upwards [hq] with n hh
    rw [← hh]
    exact hu n x hx
  refine ⟨q,?_,fun x hx => ⟨1,one_pos,?_⟩⟩
  · intro h
    obtain ⟨n,hlt,hle⟩ := ((B.raw_pos hd).and (he d (mem_insert_self _ _))).exists
    rw [h,B.raw_center] at hle
    exact hlt.not_ge hle
  · exact (he x (mem_insert_of_mem hx)).mono fun _ hn => by rwa [one_mul]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem record_exists (d : B.Node) (hd : d ≠ B.center)
    (h : ¬ ∃ q, q ≠ B.center ∧ ∀ x, B.controlled q x) (t : ℝ) :
    ∃ p q, t < B.radius (0,0) p ∧ ¬ B.controlled q p ∧
      ∀ x, B.radius (0,0) x < B.radius (0,0) p → B.controlled q x := by
  let V := (B.finite_radius (0,0) t).toFinset
  obtain ⟨q,hq,hw⟩ := B.local_control V hd
  have he : ∃ p, ¬ B.controlled q p := not_forall.mp (fun hq' => h ⟨q,hq,hq'⟩)
  obtain ⟨p,hp,hm⟩ := least_cost _ (B.finite_radius (0,0)) _ he
  refine ⟨p,q,?_,hp,fun x hx => by_contra fun hu => hx.not_ge (hm _ hu)⟩
  exact lt_of_not_ge fun hn => hp (hw p (by simpa [V] using hn))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem blocked {p q z : B.Node} (hp : ¬ B.controlled q p) (hz : B.controlled q z) :
    dot (B.cellPoint z - B.cellPoint p) (B.direction p) ≤ 0 := by
  have hne : p ≠ B.center := by rintro rfl; exact hp (B.center_controlled q)
  have hh := B.raw_monotone (.of_forall (B.rawScale_pos p)) (B.direction_limit hne)
    (B.negligible hp hz)
  rw [zero_sub] at hh
  simp only [dot, Prod.fst_neg, Prod.snd_neg, mul_neg] at hh ⊢
  linarith only [hh]
variable {D : S.Data} {G : Schedule D.tests}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem global_control (A : Anchor B G) :
    ∃ q, q ≠ B.center ∧ ∀ x, B.controlled q x := by
  by_contra h
  let d := A.route.point (B.center,0) 1
  have hd : d ≠ B.center :=
    (A.route.site_injective (B.center,0)).ne (show (1:ℤ) ≠ 0 by decide) ∘
      (fun he => he.trans (A.route.point_zero (B.center,0)).symm)
  choose p q hr hp hq using fun n : ℕ => B.record_exists d hd h n
  let r := fun n => B.radius (0,0) (p n)
  let Y := fun n => B.scaled (0,0) (r n) (p n)
  let E := fun n => B.direction (p n)
  have hrs (n) : 0 < r n := lt_of_le_of_lt (Nat.cast_nonneg _) (hr n)
  have hy (n) : rad (Y n) ≤ 1 := by
    unfold Y
    rw [B.scaled_rad _ (hrs n)]
    exact (div_self (hrs n).ne').le
  have hu (n) : p n ≠ B.center := fun he => hp n (he.symm ▸ B.center_controlled (q n))
  have he (n) : l1 (E n) = 1 := B.direction_norm (hu n)
  obtain ⟨y,hY,hy⟩ := Anchor.inside_limit tendsto_const_nhds (.of_forall hy)
  have hE := vec_limit (.of_forall (fun n => (he n).le))
  have hn : limit E ≠ 0 := by
    have hh := tendsto_nhds_unique_of_eventuallyEq (tendsto_l1 hE)
      tendsto_const_nhds (.of_forall he)
    intro hk
    rw [hk,l1_zero] at hh
    exact zero_ne_one hh
  obtain ⟨z,hz,x,u,v,hx,he⟩ := A.standard.inward_witness
    (r := r) (.of_forall fun n => (hr n).le) hy hn
  apply hz.not_ge
  apply le_of_tendsto (tendsto_dot (hx.sub hY) hE)
  filter_upwards [he] with n hh
  obtain ⟨hu,hv,i,j,hij,hi,hj⟩ := hh
  have hx' := B.controlled_intersection hij hi hj (hq n _ hu) (hq n _ hv)
  unfold Y scaled
  rw [← smul_sub,sub_sub_sub_cancel_right,dot_left_scale]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr (hrs n)).le (B.blocked (hp n) hx')
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Drawing (B : Rooted S) where
  X : B.Node → Vec
  blowup : Blowup S B.atRole X B.slope
  center_zero : X B.center = 0
  nonzero : ∃ p, X p ≠ 0
  monotone : ∀ p q, 0 ≤ dot (B.cellPoint q - B.cellPoint p) (X q - X p)
  source : ∃ s : ℕ → ℝ, (∀ n, 0 < s n) ∧ Tendsto s U (𝓝 0) ∧
    ∀ p, Tendsto (B.rawView s p) U (𝓝 (X p))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem drawing (A : Anchor B G) : Nonempty B.Drawing := by
  obtain ⟨q,hq,h⟩ := B.global_control A
  let s := B.rawScale q
  let X := fun p => limit (B.rawView s p)
  have he (p : B.Node) : Tendsto (B.rawView s p) U (𝓝 (X p)) := by
    obtain ⟨C,_,hc⟩ := h p
    apply vec_limit (K := C)
    filter_upwards [hc,B.rawScale_eq hq] with n hn hm
    rw [B.raw_norm _ (B.rawScale_pos q n), div_le_iff₀ (B.rawScale_pos q n),hm]
    exact hn
  refine ⟨X,B.at_scale id Function.injective_id s (B.rawScale_pos q)
    (B.rawScale_zero hq) X he,?_,⟨q,B.direction_ne hq⟩,
    fun p u => B.raw_monotone (.of_forall (B.rawScale_pos q)) (he p) (he u),
    ⟨s,B.rawScale_pos q,B.rawScale_zero hq,he⟩⟩
  apply tendsto_nhds_unique_of_eventuallyEq (he B.center) tendsto_const_nhds
  exact .of_forall fun n => by rw [B.raw_scaled, sub_self, smul_zero]
namespace Drawing
variable {B} (Y : B.Drawing)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def offset (i : B.Carrier) : ℝ :=
  (Y.X (B.rep i).1).2 - B.slope i * (Y.X (B.rep i).1).1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem incident (p : B.Node) (i : Fin 3) :
    (Y.X p).2 = B.slope (B.atRole p i) * (Y.X p).1 + Y.offset (B.atRole p i) := by
  have he := Y.blowup.incidence (s := p) (r := i)
    (t := (B.rep (B.atRole p i)).1) (q := (B.rep (B.atRole p i)).2)
    (B.carrier_rep (B.atRole p i)).symm
  unfold offset
  linarith only [he]
end Drawing
end Rooted
end OrchardTriple.FiniteRank
end
end SourceFiniteDrawing
section SourceFiniteExtent
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Rooted
variable {L a δ : ℝ} {S : Patches L a δ} (B : Rooted S)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem closest (y : Vec) : ∃ p, ∀ x, l1 (B.cellPoint p - y) ≤ l1 (B.cellPoint x - y) := by
  let f := fun x => l1 (B.cellPoint x - y)
  have he (t : ℝ) : {x | f x ≤ t}.Finite := by
    apply (B.finite_radius (0,0) (t + l1 (y - indexReal (0,0)))).subset
    intro x hx
    exact (rad_le_l1 _).trans ((l1_triangle _ y _).trans (add_le_add_left hx _))
  obtain ⟨p,_,h⟩ := least_cost f he (fun _ => True) ⟨B.center,trivial⟩
  exact ⟨p,fun x => h x trivial⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def nearest (y : Vec) : B.Node := (B.closest y).choose
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem nearest_le (y : Vec) (p : B.Node) :
    l1 (B.cellPoint (B.nearest y) - y) ≤ l1 (B.cellPoint p - y) :=
  (B.closest y).choose_spec p
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def baseNode (q : Index) : B.Node :=
  if q = (0,0) then B.center else B.nearest (indexReal q)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem base_zero : B.baseNode (0,0) = B.center := if_pos rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem base_le (q : Index) (p : B.Node) :
    l1 (B.cellPoint (B.baseNode q) - indexReal q) ≤ l1 (B.cellPoint p - indexReal q) + 2 := by
  unfold baseNode
  split
  · subst q
    exact (B.cell_error B.center).trans (le_add_of_nonneg_left (l1_nonneg _))
  · exact (B.nearest_le _ p).trans (le_add_of_nonneg_right (by norm_num))
namespace Drawing
variable {B} (Y : B.Drawing)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def origin (q : Index) := Y.X (B.baseNode q)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def height (q : Index) (p : B.Node) := l1 (Y.X p - Y.origin q)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem origin_zero : Y.origin (0,0) = 0 := by rw [origin,base_zero,Y.center_zero]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem height_nonneg (q : Index) (p : B.Node) : 0 ≤ Y.height q p := l1_nonneg _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def weights (q : Index) (t : ℝ) : Finset ℝ :=
  insert 0 ((B.finite_radius q t).toFinset.image (Y.height q))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def extent (q : Index) (t : ℝ) : ℝ :=
  (Y.weights q t).max' ⟨0,mem_insert_self _ _⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem extent_nonneg (q : Index) (t : ℝ) : 0 ≤ Y.extent q t :=
  Finset.le_max' _ _ (mem_insert_self _ _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem height_le {q : Index} {t : ℝ} {p : B.Node} (h : B.radius q p ≤ t) :
    Y.height q p ≤ Y.extent q t :=
  Finset.le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ (by simpa using h :
    p ∈ (B.finite_radius q t).toFinset)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem attained {q : Index} {t : ℝ} (h : 0 < Y.extent q t) :
    ∃ p, B.radius q p ≤ t ∧ Y.height q p = Y.extent q t := by
  have he : Y.extent q t ∈ Y.weights q t := Finset.max'_mem _ _
  rw [weights,mem_insert] at he
  obtain ⟨p,hp,hq⟩ := mem_image.mp (he.resolve_left h.ne')
  exact ⟨p,by simpa using hp,hq⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem extent_mono (q : Index) : Monotone (Y.extent q) := by
  intro t u h
  by_cases hh : 0 < Y.extent q t
  · obtain ⟨p,hp,he⟩ := Y.attained hh
    exact he.symm.le.trans (Y.height_le (hp.trans h))
  · exact (not_lt.mp hh).trans (Y.extent_nonneg _ _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem residual_bound {u p : B.Node} {q : Index} {i : Fin 3}
    (hi : B.atRole u i = B.atRole p i) {t : ℝ} (hu : Y.height q u ≤ t) :
    |(Y.X p - Y.origin q).2 - B.slope (B.atRole p i) * (Y.X p - Y.origin q).1| ≤ L*t := by
  let m := B.slope (B.atRole p i)
  have he : (Y.X p - Y.origin q).2 - m * (Y.X p - Y.origin q).1 =
      (Y.X u - Y.origin q).2 - m * (Y.X u - Y.origin q).1 := by
    simp only [Prod.fst_sub, Prod.snd_sub, Y.incident p i, Y.incident u i, hi, m]
    ring
  rw [he]
  apply le_trans (abs_sub _ _)
  rw [abs_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (S.patch 0).L_pos.le)
  unfold height l1
  rw [mul_add,add_comm]
  exact add_le_add (mul_le_mul_of_nonneg_right (B.slope_bound _) (abs_nonneg _))
    (le_mul_of_one_le_left (abs_nonneg _) (S.patch 0).one_le)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def crossFactor (L a : ℝ) := (1+L)*(2*L/a) + L
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem crossing {u v p : B.Node} {q : Index} {i j : Fin 3} (hij : i ≠ j)
    (hi : B.atRole u i = B.atRole p i) (hj : B.atRole v j = B.atRole p j)
    {t : ℝ} (hu : Y.height q u ≤ t) (hv : Y.height q v ≤ t) :
    Y.height q p ≤ crossFactor L a * t := by
  let m := B.slope (B.atRole p i)
  let m' := B.slope (B.atRole p j)
  let z := Y.X p - Y.origin q
  have h₁ : |z.2 - m * z.1| ≤ L*t := Y.residual_bound hi hu
  have h₂ : |z.2 - m' * z.1| ≤ L*t := Y.residual_bound hj hv
  have hd : a ≤ |m-m'| := B.cross (i := (p,i)) (j := (p,j)) hij
  have hx : |z.1| ≤ 2*L/a*t := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (S.patch 0).pos, mul_comm, mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_right hd (abs_nonneg _))
    rw [← abs_mul, show (m-m')*z.1 = (z.2-m'*z.1)-(z.2-m*z.1) by ring, two_mul]
    exact (abs_sub _ _).trans (add_le_add h₂ h₁)
  have hy : |z.2| ≤ L*t + L*|z.1| := by
    have hh := abs_add_le (z.2-m*z.1) (m*z.1)
    rw [sub_add_cancel,abs_mul] at hh
    exact hh.trans (add_le_add h₁ (mul_le_mul_of_nonneg_right (B.slope_bound _) (abs_nonneg _)))
  change |z.1| + |z.2| ≤ _
  unfold crossFactor
  linarith only [hx, hy, mul_le_mul_of_nonneg_left hx (S.patch 0).L_pos.le]
end Drawing
end Rooted
end OrchardTriple.FiniteRank
end
end SourceFiniteExtent
section SourceFiniteGrowth
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Rooted
variable {L a δ : ℝ} {S : Patches L a δ} {B : Rooted S}
namespace Drawing
variable (Y : B.Drawing)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def view (q : Index) (s : ℝ) (p : B.Node) := s⁻¹ • (Y.X p - Y.origin q)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem view_norm (q : Index) {s : ℝ} (hs : 0 < s) (p : B.Node) :
    l1 (Y.view q s p) = Y.height q p / s := by
  rw [view,l1_scale,abs_of_pos (inv_pos.mpr hs),inv_mul_eq_div]
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem view_monotone (q : Index) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (p z : B.Node) :
    0 ≤ dot (B.scaled q r z - B.scaled q r p) (Y.view q s z - Y.view q s p) := by
  unfold view scaled
  rw [← smul_sub,← smul_sub,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,
    dot_left_scale,dot_right_scale]
  exact mul_nonneg (inv_pos.mpr hr).le (mul_nonneg (inv_pos.mpr hs).le (Y.monotone p z))
variable {D : S.Data} {G : Schedule D.tests} {A : Anchor B G}
    {q : ℕ → Index} {T j : ℕ → ℕ} {r : ℕ → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem exclude (h : A.Prepared q T) (hr : ∀ᶠ n in U, (T n : ℝ) ≤ r n)
    (hj : Tendsto j U atTop) {p : ℕ → B.Node}
    (hp : ∀ᶠ n in U, B.radius (q n) (p n) ≤ (1+1/((j n : ℝ)+1))*r n ∧
      ((j n : ℝ)+1) * Y.extent (q n) (r n) < Y.height (q n) (p n)) : False := by
  let s := fun n => Y.height (q n) (p n)
  let V := fun n => Y.view (q n) (s n)
  let H := fun n => B.scaled (q n) (r n)
  have hpos : ∀ᶠ n in U, 0 < r n := (h.large hr).eventually (eventually_gt_atTop 0)
  have hs : ∀ᶠ n in U, 0 < s n := by
    filter_upwards [hp] with n hn
    exact (mul_nonneg (by positivity) (Y.extent_nonneg _ _)).trans_lt hn.2
  have he : ∀ᶠ n in U, l1 (V n (p n)) = 1 := by
    filter_upwards [hs] with n hn
    rw [show V n (p n) = Y.view (q n) (s n) (p n) from rfl, Y.view_norm _ hn]
    exact div_self hn.ne'
  have hv := vec_limit (he.mono fun _ hn => hn.le)
  have hne : limit (fun n => V n (p n)) ≠ 0 := by
    have hh := tendsto_nhds_unique_of_eventuallyEq (tendsto_l1 hv) tendsto_const_nhds he
    intro hz
    rw [hz,l1_zero] at hh
    exact zero_ne_one hh
  have hi := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hj
  have hk : Tendsto (fun n => 1+1/((j n : ℝ)+1)) U (𝓝 1) := by
    simpa using hi.const_add 1
  have hh : ∀ᶠ n in U, rad (H n (p n)) ≤ 1+1/((j n : ℝ)+1) := by
    filter_upwards [hpos,hp] with n hn hn'
    unfold H
    rw [B.scaled_rad _ hn,div_le_iff₀ hn]
    exact hn'.1
  obtain ⟨y,hp',hy⟩ := Anchor.inside_limit hk hh
  obtain ⟨z,hz,x,u,v,hx,he⟩ := h.inward_witness hr hy hne
  have hzero : Tendsto (fun n => V n (x n)) U (𝓝 0) := by
    apply tendsto_of_l1
    intro ε hε
    have hlim := hi.const_mul (crossFactor L a)
    rw [mul_zero] at hlim
    filter_upwards [he,hs,hp,(tendsto_order.mp hlim).2 _ hε] with n hh hn hk ht
    obtain ⟨hu,hv,i,k,hij,h₁,h₂⟩ := hh
    have hc := Y.crossing hij h₁ h₂ (Y.height_le hu.le) (Y.height_le hv.le)
    rw [sub_zero]
    unfold V
    rw [Y.view_norm _ hn]
    apply le_trans _ ht.le
    rw [Function.comp_apply, mul_one_div, div_le_div_iff₀ hn (by positivity)]
    have hL := (S.patch 0).L_pos
    have ha := (S.patch 0).pos
    have hcf : 0 ≤ crossFactor L a := by unfold crossFactor; positivity
    have hh' := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (j n : ℝ)+1)
    exact hh'.trans (by
      rw [mul_assoc, mul_comm (Y.extent _ _)]
      exact mul_le_mul_of_nonneg_left hk.2.le hcf)
  apply hz.not_ge
  have hm := ge_of_tendsto (tendsto_dot (hx.sub hp') (hzero.sub hv))
    (show ∀ᶠ n in U, 0 ≤ dot (H n (x n) - H n (p n)) (V n (x n) - V n (p n)) from
      (hpos.and hs).mono fun n hn => Y.view_monotone _ hn.1 hn.2 _ _)
  rw [zero_sub] at hm
  simp only [dot, Prod.fst_neg, Prod.snd_neg, mul_neg] at hm ⊢
  linarith only [hm]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Stretch (q : Index) (T j : ℕ) : Prop :=
  ∀ r : ℝ, (T : ℝ) ≤ r →
    Y.extent q ((1+1/((j:ℝ)+1))*r) ≤ ((j:ℝ)+1) * Y.extent q r
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem violation {q : Index} {T j : ℕ} (h : ¬ Y.Stretch q T j) :
    ∃ r : ℝ, ∃ p : B.Node, (T : ℝ) ≤ r ∧ B.radius q p ≤ (1+1/((j:ℝ)+1))*r ∧
      ((j:ℝ)+1) * Y.extent q r < Y.height q p := by
  unfold Stretch at h
  push Not at h
  obtain ⟨r,hr,hh⟩ := h
  obtain ⟨p,hp,he⟩ := Y.attained ((mul_nonneg (by positivity) (Y.extent_nonneg _ _)).trans_lt hh)
  exact ⟨r,p,hr,hp,hh.trans_eq he.symm⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem stretch (h : A.Prepared q T) : ∃ j, ∀ᶠ n in U, Y.Stretch (q n) (T n) j := by
  by_contra he
  have hh (j) : ∀ᶠ n in U, ¬ Y.Stretch (q n) (T n) j :=
    Ultrafilter.eventually_not.mpr (fun hn => he ⟨j,hn⟩)
  obtain ⟨j,hj,hf⟩ := slow _ hh
  let E := fun n (z : ℝ × B.Node) => (T n : ℝ) ≤ z.1 ∧
    B.radius (q n) z.2 ≤ (1+1/((j n:ℝ)+1))*z.1 ∧
      ((j n:ℝ)+1) * Y.extent (q n) z.1 < Y.height (q n) z.2
  let z := fun n => Classical.epsilon (E n)
  have hz : ∀ᶠ n in U, E n (z n) := by
    filter_upwards [hf] with n hn
    obtain ⟨r,p,hp⟩ := Y.violation (hn (j n) le_rfl)
    exact Classical.epsilon_spec (p := E n) ⟨(r,p),hp⟩
  exact Y.exclude (p := fun n => (z n).2) (r := fun n => (z n).1)
    h (hz.mono fun _ hn => hn.1) hj (hz.mono fun _ hn => hn.2)
variable {Y}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Stretch.iterate {q : Index} {T j : ℕ} (h : Y.Stretch q T j) (k : ℕ) :
    Y.extent q ((1+1/((j:ℝ)+1))^k * T) ≤ ((j:ℝ)+1)^k * Y.extent q T := by
  have h₁ : 1 ≤ 1+1/((j:ℝ)+1) := le_add_of_nonneg_right (by positivity)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
    exact (h _ (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ h₁))).trans
      (mul_le_mul_of_nonneg_left ih (by positivity))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Stretch.nonzero {q : Index} {T j : ℕ} (h : Y.Stretch q T j) (ht : 0 < T) :
    0 < Y.extent q T := by
  obtain ⟨p,hp⟩ : ∃ p, Y.X p ≠ Y.origin q := by
    by_cases hz : Y.origin q = 0
    · rw [hz]; exact Y.nonzero
    · exact ⟨B.center, by rw [Y.center_zero]; exact Ne.symm hz⟩
  have h₁ : 1 < 1+1/((j:ℝ)+1) := lt_add_of_pos_right _ (by positivity)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (B.radius q p / T) h₁
  have hr := (div_lt_iff₀ (by positivity : 0 < (T : ℝ))).mp hk
  have he : 0 < Y.height q p := l1_pos (sub_ne_zero.mpr hp)
  have hh := he.trans_le ((Y.height_le hr.le).trans (h.iterate k))
  exact pos_of_mul_pos_right hh (by positivity)
variable (Y)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem positive (h : A.Prepared q T) : ∀ᶠ n in U, 0 < Y.extent (q n) (T n) := by
  obtain ⟨_,hj⟩ := Y.stretch h
  filter_upwards [hj,h.grows.eventually (eventually_gt_atTop 0)] with n hn ht
  exact hn.nonzero ht
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem growth (h : A.Prepared q T) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in U, Y.extent (q n) (K*T n) ≤ C*Y.extent (q n) (T n) := by
  obtain ⟨j,hj⟩ := Y.stretch h
  have h₁ : 1 < 1+1/((j:ℝ)+1) := lt_add_of_pos_right _ (by positivity)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt K h₁
  refine ⟨((j:ℝ)+1)^k,by positivity,?_⟩
  filter_upwards [hj] with n hn
  exact (Y.extent_mono _ (mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg _))).trans
    (hn.iterate k)
end Drawing
end Rooted
end OrchardTriple.FiniteRank
end
end SourceFiniteGrowth
section SourceFiniteRelation
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure PlaneData (R : Vec → Vec → Prop) (w : Fin 3 → Vec) (m : Fin 3 → ℝ) : Prop where
  independent : ∀ i j, i ≠ j → det (w i) (w j) ≠ 0
  distinct : ∀ i j, i ≠ j → m i ≠ m j
  full : ∀ x, ∃ u, R x u
  mono : ∀ {x y u v}, R x u → R y v → 0 ≤ dot (y-x) (v-u)
  bounded : ∀ K : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ {x u}, R x u → l1 x ≤ K → l1 u ≤ C
  origin : R 0 0
  nonzero : ∃ x u, R x u ∧ u ≠ 0
  shift : ∀ (x : Vec) (i : Fin 3) (t : ℝ), ∃ u v,
    R x u ∧ R (x+t • w i) v ∧ v.2-u.2 = m i * (v.1-u.1)
namespace Rooted
variable {L a δ : ℝ} {S : Patches L a δ} {B : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {A : Anchor B G}
    {q : ℕ → Index} {T : ℕ → ℕ}
namespace Anchor.Prepared
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem positive (h : A.Prepared q T) : ∀ᶠ n in U, 0 < (T n : ℝ) :=
  (tendsto_natCast_atTop_atTop.comp h.grows).eventually (eventually_gt_atTop 0)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem sample_at (h : A.Prepared q T) (y : Vec) :
    Nonempty (A.Drawn q (fun n => (T n : ℝ)) y) :=
  h.sample (.of_forall fun _ => le_rfl) _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mesh_small (h : A.Prepared q T) :
    Tendsto (fun n => 2/(T n : ℝ)) U (𝓝 0) :=
  ((tendsto_natCast_atTop_atTop.comp h.grows) :
    Tendsto (fun n => (T n : ℝ)) U atTop).const_div_atTop _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem base_limit (h : A.Prepared q T) :
    Tendsto (fun n => B.scaled (q n) (T n) (B.baseNode (q n))) U (𝓝 0) := by
  obtain ⟨Z⟩ := h.sample_at 0
  have hh := (tendsto_l1 Z.atTarget).add h.mesh_small
  rw [l1_zero,zero_add] at hh
  apply tendsto_of_l1
  intro ε hε
  filter_upwards [h.positive, (tendsto_order.mp hh).2 ε hε] with n hn ht
  rw [sub_zero]
  apply le_trans _ ht.le
  unfold scaled
  rw [l1_scale,l1_scale,abs_of_pos (inv_pos.mpr hn),inv_mul_eq_div,inv_mul_eq_div,← add_div]
  exact div_le_div_of_nonneg_right (B.base_le _ _) hn.le
end Anchor.Prepared
namespace Drawing
variable (Y : B.Drawing)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def std (q : Index) (T : ℕ) (p : B.Node) : Vec := Y.view q (Y.extent q T) p
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Relation (q : ℕ → Index) (T : ℕ → ℕ) (x u : Vec) : Prop :=
  ∃ p : ℕ → B.Node, Tendsto (fun n => B.scaled (q n) (T n) (p n)) U (𝓝 x) ∧
    Tendsto (fun n => Y.std (q n) (T n) (p n)) U (𝓝 u)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem std_bound (h : A.Prepared q T) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in U, ∀ p : B.Node, rad (B.scaled (q n) (T n) p) ≤ K →
      l1 (Y.std (q n) (T n) p) ≤ C := by
  obtain ⟨C,hC,hc⟩ := Y.growth h K
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,h.positive,Y.positive h] with n hn ht hs
  intro p hp
  rw [B.scaled_rad _ ht, div_le_iff₀ ht] at hp
  rw [std,Y.view_norm _ hs,div_le_iff₀ hs]
  exact (Y.height_le hp).trans hn
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem std_limit (h : A.Prepared q T) {p : ℕ → B.Node} {x : Vec}
    (hx : Tendsto (fun n => B.scaled (q n) (T n) (p n)) U (𝓝 x)) :
    ∃ u, Tendsto (fun n => Y.std (q n) (T n) (p n)) U (𝓝 u) := by
  obtain ⟨C,_,hc⟩ := Y.std_bound h (rad x + 1)
  refine ⟨_,vec_limit (K := C) ?_⟩
  filter_upwards [hc,(tendsto_order.mp (tendsto_rad hx)).2 _ (lt_add_one _)] with n hn hk
  exact hn _ hk.le
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem view_incident (q : Index) (s : ℝ) {p z : B.Node} {i j : Fin 3}
    (h : B.atRole p i = B.atRole z j) :
    (Y.view q s z).2 - (Y.view q s p).2 =
      B.slope (B.atRole p i) * ((Y.view q s z).1 - (Y.view q s p).1) := by
  simp only [view,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul,
    ← mul_sub,sub_sub_sub_cancel_right,Y.blowup.incidence h]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem plane (h : A.Prepared q T) : PlaneData (Y.Relation q T) A.w A.m := by
  refine ⟨fun _ _ hij => A.w_det hij,fun _ _ hij => A.m_ne hij,?_,?_,?_,?_,?_,?_⟩
  · intro x
    obtain ⟨Z⟩ := h.sample_at x
    obtain ⟨u,hu⟩ := Y.std_limit h Z.atTarget
    exact ⟨u,Z.node,Z.atTarget,hu⟩
  · rintro x y u v ⟨p,hp,hu⟩ ⟨z,hz,hv⟩
    apply ge_of_tendsto (tendsto_dot (hz.sub hp) (hv.sub hu))
    filter_upwards [h.positive,Y.positive h] with n hn hs
    exact Y.view_monotone _ hn hs _ _
  · intro K
    obtain ⟨C,hC,hc⟩ := Y.std_bound h (K+1)
    refine ⟨C,hC,?_⟩
    rintro x u ⟨p,hp,hu⟩ hx
    apply le_of_tendsto (tendsto_l1 hu)
    have hh' : rad x < K+1 := ((rad_le_l1 x).trans hx).trans_lt (lt_add_one _)
    filter_upwards [hc,(tendsto_order.mp (tendsto_rad hp)).2 _ hh'] with n hn hk
    exact hn _ hk.le
  · refine ⟨fun n => B.baseNode (q n),h.base_limit,?_⟩
    simp [std,view,origin]
  · let Q := fun n p => B.radius (q n) p ≤ (T n : ℝ) ∧
      Y.height (q n) p = Y.extent (q n) (T n)
    let p := fun n => Classical.epsilon (Q n)
    have hh : ∀ᶠ n in U, Q n (p n) :=
      (Y.positive h).mono fun n hn => Classical.epsilon_spec (Y.attained hn)
    have he : ∀ᶠ n in U, rad (B.scaled (q n) (T n) (p n)) ≤ 1 := by
      filter_upwards [hh,h.positive] with n hn ht
      rw [B.scaled_rad _ ht,div_le_one ht]
      exact hn.1
    obtain ⟨x,hx,_⟩ := Anchor.inside_limit tendsto_const_nhds he
    obtain ⟨u,hu⟩ := Y.std_limit h hx
    refine ⟨x,u,⟨p,hx,hu⟩,?_⟩
    have hone : l1 u = 1 := by
      apply tendsto_nhds_unique_of_eventuallyEq (tendsto_l1 hu) tendsto_const_nhds
      filter_upwards [hh,Y.positive h] with n hn hs
      rw [std,Y.view_norm _ hs,hn.2,div_self hs.ne']
    intro hz
    rw [hz,l1_zero] at hone
    exact zero_ne_one hone
  · intro x i t
    obtain ⟨Z⟩ := h.sample_at x
    obtain ⟨u,hu⟩ := Y.std_limit h Z.atTarget
    obtain ⟨v,hv⟩ := Y.std_limit h (Z.trajectory i t)
    refine ⟨u,v,⟨Z.node,Z.atTarget,hu⟩,⟨Z.neighbor i t,Z.trajectory i t,hv⟩,?_⟩
    apply tendsto_nhds_unique_of_eventuallyEq (hv.snd_nhds.sub hu.snd_nhds)
      ((Z.slope i).mul (hv.fst_nhds.sub hu.fst_nhds))
    exact .of_forall fun n => Y.view_incident _ _ (Z.neighbor_label i t n).symm
end Drawing
end Rooted
end OrchardTriple.FiniteRank
end
end SourceFiniteRelation
section SourceFiniteResidual
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace PlaneData
variable {R : Vec → Vec → Prop} {w : Fin 3 → Vec} {m : Fin 3 → ℝ} (H : PlaneData R w m)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem difference_bound {u v : Vec} {M : ℝ} (hu : l1 u ≤ M) (hv : l1 v ≤ M) :
    l1 (u-v) ≤ 2*M := by
  rw [sub_eq_add_neg, two_mul]
  exact (l1_add _ _).trans (add_le_add hu ((l1_neg _).le.trans hv))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def cut (R : Vec → Vec → Prop) (e : Vec) (a : ℝ) (M : ℝ) : Set Vec :=
  {x | ∃ u v, R x u ∧ R x v ∧ l1 u ≤ M ∧ l1 v ≤ M ∧ dot e u < a ∧ a < dot e v}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include H in
theorem thin (e : Vec) (a M : ℝ) : IsNowhereDense (cut R e a M) := by
  rw [isNowhereDense_iff_forall_notMem_nhds]
  rintro x ⟨_,v,_,hv,_,hv',_,hgt⟩ h
  have hid : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlim : Tendsto (fun s : ℝ => x + s • e) (𝓝[>] 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (hid.smul (tendsto_const_nhds (x := e)))
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hh⟩ := (ht.and (hlim.eventually (eventually_mem_set.mpr h))).exists
  let z := x + t • e
  have hz : ∃ᶠ y in 𝓝 z, y ∈ cut R e a M := mem_closure_iff_frequently.mp hh
  have hzero : Tendsto (fun y => l1 (y-z)*(2*M)) (𝓝 z) (𝓝 0) := by
    simpa [l1_zero] using (tendsto_l1 ((show Tendsto id (𝓝 z) (𝓝 z) from tendsto_id).sub_const z)).mul_const (2*M)
  apply (mul_pos ht (sub_pos.mpr hgt)).not_ge
  apply ge_of_tendsto_of_frequently hzero
  apply hz.mono
  rintro y ⟨u,_,hu,_,hu',_,hlt,_⟩
  have he : dot (y-z) (u-v) = dot (y-x) (u-v) + t * (dot e v - dot e u) := by
    simp [dot,z]
    ring
  apply le_trans _ ((le_abs_self _).trans ((dot_bound (y-z) (u-v)).trans
    (mul_le_mul_of_nonneg_left (difference_bound hu' hv') (l1_nonneg _))))
  rw [he]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hlt.le _) ht.le).trans
    (le_add_of_nonneg_left (H.mono hv hu))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include H in
theorem residual_order (e : Vec) :
    ∀ᶠ x in residual Vec, ∀ u v, R x u → R x v → dot e v ≤ dot e u := by
  have hh : ∀ᶠ x in residual Vec, ∀ a : ℚ, ∀ M : ℕ, x ∉ cut R e a M := by
    apply eventually_countable_forall.mpr
    intro a
    apply eventually_countable_forall.mpr
    intro M
    exact (H.thin e a M).isMeagre
  filter_upwards [hh] with x hx
  intro u v hu hv
  by_contra! h
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn h
  obtain ⟨M,hM⟩ := exists_nat_gt (max (l1 u) (l1 v))
  exact hx a M ⟨u,v,hu,hv,(le_max_left _ _).trans hM.le,
    (le_max_right _ _).trans hM.le,ha,ha'⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include H in
theorem unique_residual :
    ∀ᶠ x in residual Vec, ∀ u v, R x u → R x v → u = v := by
  filter_upwards [H.residual_order (1,0),H.residual_order (0,1)] with x h k
  intro u v hu hv
  ext
  · simpa [dot] using le_antisymm (h _ _ hv hu) (h _ _ hu hv)
  · simpa [dot] using le_antisymm (k _ _ hv hu) (k _ _ hu hv)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem translated {P : Vec → Prop} (h : ∀ᶠ x in residual Vec, P x) (t : Vec) :
    ∀ᶠ x in residual Vec, P (x+t) :=
  (show Tendsto (Homeomorph.addRight t) (residual Vec) (residual Vec) from
    (Homeomorph.addRight t).residual_map_eq.le).eventually h
end PlaneData
end OrchardTriple.FiniteRank
end
end SourceFiniteResidual
section SourceFiniteBranch
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure PlaneBranch (R : Vec → Vec → Prop) (w : Fin 3 → Vec) (m : Fin 3 → ℝ)
    (F : Vec → Vec) : Prop where
  data : PlaneData R w m
  local_bound : ∃ C : ℝ, 0 < C ∧ ∀ x, l1 x ≤ 1 → l1 (F x) ≤ C
  paired : ∀ {x u}, R x u → ∀ y, 0 ≤ dot (y-x) (F y-u)
  shift : ∀ x i (t : ℝ), (F (x+t • w i)).2 - (F x).2 =
    m i * ((F (x+t • w i)).1 - (F x).1)
namespace PlaneData
variable {R : Vec → Vec → Prop} {w : Fin 3 → Vec} {m : Fin 3 → ℝ} (H : PlaneData R w m)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem auxiliary : ∃ f : Ultrafilter Vec, (f : Filter Vec) ≤ 𝓝 0 ∧
    (f : Filter Vec) ≤ residual Vec := by
  have : (𝓝 (0 : Vec) ⊓ residual Vec).NeBot := by
    apply inf_neBot_iff.mpr
    intro s hs t ht
    have hh := mem_closure_iff_frequently.mp ((dense_of_mem_residual ht) 0)
    exact frequently_iff.mp hh hs
  exact ⟨Ultrafilter.of _, (Ultrafilter.of_le _).trans inf_le_left,
    (Ultrafilter.of_le _).trans inf_le_right⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem small_limit {f : Ultrafilter Vec} (hf : (f : Filter Vec) ≤ 𝓝 0) (x : Vec) :
    Tendsto (fun t => t+x) f (𝓝 x) := by
  simpa using (show Tendsto id (f : Filter Vec) (𝓝 0) from tendsto_id.mono_left hf).add_const x
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include H in
theorem branch : ∃ F, PlaneBranch R w m F := by
  obtain ⟨f,hf,hr⟩ := auxiliary
  choose g hg using H.full
  have small (x : Vec) := tendsto_l1 (small_limit hf x)
  have he (x : Vec) : ∃ u, Tendsto (fun t => g (t+x)) f (𝓝 u) := by
    obtain ⟨C,_,hc⟩ := H.bounded (l1 x + 1)
    have hh : ∀ᶠ t in (f : Filter Vec), g (t+x) ∈ Metric.closedBall (0 : Vec) C := by
      filter_upwards [(tendsto_order.mp (small x)).2 _ (lt_add_one _)] with t ht
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_l1 _).trans (hc (hg _) ht.le)
    obtain ⟨u,_,hu⟩ := (isCompact_closedBall (0 : Vec) C).ultrafilter_le_nhds'
      (f.map fun t => g (t+x)) hh
    rw [Ultrafilter.coe_map] at hu
    exact ⟨u,hu⟩
  choose F hF using he
  refine ⟨F,H,?_,?_,?_⟩
  · obtain ⟨C,hC,hc⟩ := H.bounded 2
    refine ⟨C,hC,fun x hx => ?_⟩
    apply le_of_tendsto (tendsto_l1 (hF x))
    filter_upwards [(tendsto_order.mp (small x)).2 2 (by linarith)] with t ht
    exact hc (hg _) ht.le
  · intro x u hu y
    apply ge_of_tendsto (tendsto_dot ((small_limit hf y).sub_const x) ((hF y).sub_const u))
    exact .of_forall fun _ => H.mono hu (hg _)
  · intro x i s
    let y := x + s • w i
    apply tendsto_nhds_unique_of_eventuallyEq ((hF y).snd_nhds.sub (hF x).snd_nhds)
      (((hF y).fst_nhds.sub (hF x).fst_nhds).const_mul (m i))
    filter_upwards [(translated H.unique_residual x).filter_mono hr,
      (translated H.unique_residual y).filter_mono hr] with t hx hy
    obtain ⟨u,v,hu,hv,hh⟩ := H.shift (t+x) i s
    rw [add_assoc] at hv
    have h₁ := hx _ _ hu (hg _)
    have h₂ := hy _ _ hv (hg _)
    rw [h₁,h₂] at hh
    exact hh
end PlaneData
end OrchardTriple.FiniteRank
end
end SourceFiniteBranch
section SourceFiniteIncrements
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace PlaneBranch
variable {R : Vec → Vec → Prop} {w : Fin 3 → Vec} {m : Fin 3 → ℝ} {F : Vec → Vec} (H : PlaneBranch R w m F)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem span {u v : Vec} (h : det u v ≠ 0) (x : Vec) :
    ∃ a b : ℝ, x = a • u + b • v := by
  refine ⟨det x v / det u v, det u x / det u v,?_⟩
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    <;> field_simp <;> unfold det <;> ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem two_lines {x : Vec} {a b : ℝ} (h : a ≠ b) (hx : x.2 = a*x.1) (hy : x.2 = b*x.1) :
    x = 0 := by
  have he : x.1 = 0 := by
    by_contra he
    exact h (mul_right_cancel₀ he (hx.symm.trans hy))
  exact Prod.ext he (by rw [hx,he,mul_zero]; rfl)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rectangle (x p q : Vec) (F : Vec → Vec) :
    F (x+q+p) - F (x+q) - (F (x+p) - F x) =
    F (x+p+q) - F (x+p) - (F (x+q) - F x) := by
  rw [add_right_comm x q p]
  abel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include H in
theorem parallel (x q : Vec) (i : Fin 3) (a : ℝ) :
    let z := F (x+q+a • w i) - F (x+q) - (F (x+a • w i) - F x)
    z.2 = m i * z.1 := by
  simp only [Prod.snd_sub,Prod.fst_sub,H.shift, mul_sub]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include H in
theorem commute (x : Vec) {i j : Fin 3} (h : i ≠ j) (a b : ℝ) :
    F (x+b • w j+a • w i) - F (x+b • w j) = F (x+a • w i) - F x := by
  apply sub_eq_zero.mp
  apply two_lines (H.data.distinct i j h) (H.parallel x (b • w j) i a)
  rw [rectangle]
  exact H.parallel x (a • w i) j b
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem others (i : Fin 3) : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  fin_cases i
  · exact ⟨1,2,by decide⟩
  · exact ⟨0,2,by decide⟩
  · exact ⟨0,1,by decide⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include H in
theorem fixed (x y : Vec) (i : Fin 3) (a : ℝ) :
    F (x+y+a • w i) - F (x+y) = F (x+a • w i) - F x := by
  obtain ⟨j,k,hj,hk,hjk⟩ := others i
  obtain ⟨b,c,rfl⟩ := span (H.data.independent _ _ hjk) y
  rw [← add_assoc x,H.commute _ hk,H.commute _ hj]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include H in
theorem increments (x y z : Vec) :
    F (x+y+z) - F (x+y) = F (x+z) - F x := by
  obtain ⟨b,c,rfl⟩ := span (H.data.independent 0 1 (by decide)) z
  rw [← add_assoc (x+y),← add_assoc x (b • w 0),add_right_comm x y (b • w 0)]
  have he := H.fixed x y 0 b
  have hf := H.fixed (x+b • w 0) y 1 c
  rw [add_right_comm x y (b • w 0)] at he
  exact sub_eq_sub_iff_add_eq_add.mpr (by
    have hh := congrArg₂ (· + ·) he hf
    linear_combination (norm := abel) hh)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include H in
theorem additive (x y : Vec) : F (x+y) - F 0 = (F x - F 0) + (F y - F 0) := by
  have hh := H.increments 0 x y
  rw [zero_add,zero_add] at hh
  rw [← sub_add_sub_cancel _ (F x) (F 0),hh,add_comm]
end PlaneBranch
end OrchardTriple.FiniteRank
end
end SourceFiniteIncrements
section SourceFiniteAffine
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace PlaneBranch
variable {R : Vec → Vec → Prop} {w : Fin 3 → Vec} {m : Fin 3 → ℝ} {F : Vec → Vec} (H : PlaneBranch R w m F)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def incrementsHom : Vec →+ Vec where
  toFun x := F x - F 0
  map_zero' := sub_self _
  map_add' := H.additive
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem hom_continuous : Continuous H.incrementsHom := by
  obtain ⟨C,_,hc⟩ := H.local_bound
  have he : {x : Vec | l1 x ≤ 1} ∈ 𝓝 0 :=
    (continuous_l1.tendsto 0).eventually (ge_mem_nhds (by rw [l1_zero]; norm_num))
  apply H.incrementsHom.continuous_of_isBounded_nhds_zero he
  apply (Metric.isBounded_iff_subset_closedBall 0).mpr
  refine ⟨2*C,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (norm_le_l1 _).trans (PlaneData.difference_bound (hc x hx)
    (hc 0 (by rw [l1_zero]; norm_num)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include H in
theorem continuous : Continuous F := by
  have hh : Continuous (fun x => F x - F 0) := H.hom_continuous
  simpa only [sub_add_cancel] using hh.add_const (F 0)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include H in
theorem unique {x u : Vec} (hu : R x u) : F x = u := by
  let e := u - F x
  have hid : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlim : Tendsto (fun s : ℝ => x + s • e) (𝓝[>] 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (hid.smul (tendsto_const_nhds (x := e)))
  have hh : 0 ≤ dot e (F x - u) := by
    apply ge_of_tendsto (tendsto_dot (tendsto_const_nhds (x := e))
      (((H.continuous.tendsto x).comp hlim).sub_const u))
    have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    filter_upwards [ht] with t hp
    have hm := H.paired hu (x+t • e)
    rw [add_sub_cancel_left,dot_left_scale] at hm
    exact nonneg_of_mul_nonneg_right hm hp
  by_contra h
  have hp := dot_self_pos (show e ≠ 0 from sub_ne_zero.mpr (Ne.symm h))
  rw [← neg_sub u (F x)] at hh
  change 0 ≤ dot e (-e) at hh
  simp only [dot, Prod.fst_neg, Prod.snd_neg, mul_neg] at hh hp
  linarith only [hh,hp]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def linear : Vec →L[ℝ] Vec := H.incrementsHom.toRealLinearMap H.hom_continuous
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem apply_linear (x : Vec) : H.linear x = F x := by
  change F x - F 0 = F x
  rw [H.unique H.data.origin, sub_zero]
end PlaneBranch
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def FitsTriple (M : Vec →L[ℝ] Vec) (w : Fin 3 → Vec) (m : Fin 3 → ℝ) : Prop :=
  ∀ i, (M (w i)).2 = m i * (M (w i)).1
namespace PlaneData
variable {R : Vec → Vec → Prop} {w : Fin 3 → Vec} {m : Fin 3 → ℝ} (H : PlaneData R w m)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include H in
theorem linear : ∃ M : Vec →L[ℝ] Vec, FitsTriple M w m ∧ ∀ {x u}, R x u → M x = u := by
  obtain ⟨F,hF⟩ := H.branch
  refine ⟨hF.linear, ?_, fun {_ _} hu => (hF.apply_linear _).trans (hF.unique hu)⟩
  intro i
  have hh := hF.shift 0 i 1
  simpa only [one_smul,zero_add,hF.unique H.origin,Prod.fst_zero,Prod.snd_zero,
    sub_zero,hF.apply_linear] using hh
end PlaneData
namespace FitsTriple
variable {M N : Vec →L[ℝ] Vec} {w : Fin 3 → Vec} {m : Fin 3 → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem sub (hu : FitsTriple M w m) (hv : FitsTriple N w m) :
    FitsTriple (M-N) w m := by
  intro i
  simp only [sub_apply,Prod.fst_sub,Prod.snd_sub,hu i,hv i,mul_sub]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem scale (hu : FitsTriple M w m) (s : ℝ) : FitsTriple (s • M) w m := by
  intro i
  simp only [smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hu i]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem single (hu : FitsTriple M w m) {i j : Fin 3}
    (h : det (w i) (w j) ≠ 0) (he : (M (w i)).1 = 0) (x : Vec) :
    (M x).2 = m j * (M x).1 := by
  obtain ⟨s,t,rfl⟩ := PlaneBranch.span h x
  simp only [map_add,map_smul,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
    smul_eq_mul,hu i,hu j,he]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem vanish (hu : FitsTriple M w m)
    (hw : ∀ i j, i ≠ j → det (w i) (w j) ≠ 0) (hm : ∀ i j, i ≠ j → m i ≠ m j)
    {i : Fin 3} (he : (M (w i)).1 = 0) (x : Vec) : M x = 0 := by
  obtain ⟨j,k,hj,hk,hjk⟩ := PlaneBranch.others i
  exact PlaneBranch.two_lines (hm _ _ hjk)
    (hu.single (hw _ _ hj) he x) (hu.single (hw _ _ hk) he x)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem agree (hu : FitsTriple M w m) (hv : FitsTriple N w m)
    (hw : ∀ i j, i ≠ j → det (w i) (w j) ≠ 0) (hm : ∀ i j, i ≠ j → m i ≠ m j)
    {i : Fin 3} (he : (M (w i)).1 = (N (w i)).1) : M = N := by
  apply ContinuousLinearMap.ext
  intro x
  exact sub_eq_zero.mp ((hu.sub hv).vanish hw hm (i := i) (sub_eq_zero.mpr he) x)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem bijective (hu : FitsTriple M w m)
    (hm : ∀ i j, i ≠ j → m i ≠ m j)
    (he : ∀ i, (M (w i)).1 ≠ 0) : Function.Bijective M := by
  have hd : det (M (w 0)) (M (w 1)) ≠ 0 := by
    have hh : det (M (w 0)) (M (w 1)) =
        (M (w 0)).1 * (M (w 1)).1 * (m 1 - m 0) := by
      rw [det,hu 0,hu 1]
      ring
    rw [hh]
    exact mul_ne_zero (mul_ne_zero (he 0) (he 1)) (sub_ne_zero.mpr (hm 1 0 (by decide)))
  have hs : Function.Surjective M := by
    intro x
    obtain ⟨s,t,hx⟩ := PlaneBranch.span hd x
    exact ⟨s • w 0 + t • w 1, by rw [map_add,map_smul,map_smul]; exact hx.symm⟩
  exact ⟨(LinearMap.injective_iff_surjective (f := M.toLinearMap)).mpr hs,hs⟩
end FitsTriple
end OrchardTriple.FiniteRank
end
end SourceFiniteAffine
section SourceFiniteScale
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Rooted
variable {L a δ : ℝ} {S : Patches L a δ} (B : Rooted S)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def dir (D : S.Data) (l : B.Carrier) : Vec := (mesh L a)⁻¹ • B.velocity D l
variable {B} {D : S.Data} {G : Schedule D.tests} {A : Anchor B G}
    {q : ℕ → Index} {T : ℕ → ℕ}
namespace Anchor
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem projection (A : Anchor B G) (l : B.Carrier) :
    2 ≤ (B.dir D l).1 + B.slope l * (B.dir D l).2 := by
  have hh : sep L a ≤ B.wx D l + B.slope l * B.wy D l :=
    A.route.velocity_projection A.rich.good l
  simp only [dir,velocity,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  rw [mul_left_comm (B.slope l),← mul_add, le_inv_mul_iff₀ (mesh_pos S)]
  unfold mesh
  linarith only [hh]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem projection_pos (A : Anchor B G) (i : Fin 3) : 0 < (A.w i).1 + A.m i * (A.w i).2 :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (A.projection (B.atRole A.p i))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def targetNode (A : Anchor B G) (q : Index) (T : ℕ) :=
  B.nearest (indexReal q + (T : ℝ) • A.w 0)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Prepared.target_limit (h : A.Prepared q T) :
    Tendsto (fun n => B.scaled (q n) (T n) (A.targetNode (q n) (T n))) U (𝓝 (A.w 0)) := by
  obtain ⟨Z⟩ := h.sample_at (A.w 0)
  apply tendsto_of_l1
  intro ε hε
  have hh := tendsto_l1 (Z.atTarget.sub_const (A.w 0))
  rw [sub_self,l1_zero] at hh
  filter_upwards [h.positive, (tendsto_order.mp hh).2 ε hε] with n hn hk
  apply le_trans _ hk.le
  let t := (T n : ℝ)
  let y := indexReal (q n) + t • A.w 0
  have he (p : B.Node) : B.scaled (q n) t p - A.w 0 = t⁻¹ • (B.cellPoint p - y) := by
    unfold scaled y
    rw [← sub_sub,smul_sub _ _ (t • _),inv_smul_smul₀ (show t ≠ 0 from hn.ne')]
  rw [he,he,l1_scale,l1_scale]
  exact mul_le_mul_of_nonneg_left (B.nearest_le _ _) (abs_nonneg _)
end Anchor
namespace Drawing
variable (Y : B.Drawing)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem linear_view (h : A.Prepared q T) :
    ∃ M : Vec →L[ℝ] Vec, FitsTriple M A.w A.m ∧ (∀ i, 0 < (M (A.w i)).1) ∧
      ∀ {p : ℕ → B.Node} {x : Vec}, Tendsto (fun n => B.scaled (q n) (T n) (p n)) U (𝓝 x) →
        Tendsto (fun n => Y.std (q n) (T n) (p n)) U (𝓝 (M x)) := by
  have hd := Y.plane h
  obtain ⟨M,hm,hM⟩ := hd.linear
  refine ⟨M,hm,?_,?_⟩
  · intro i
    have hn : (M (A.w i)).1 ≠ 0 := by
      intro he
      obtain ⟨x,u,hu,hn⟩ := hd.nonzero
      exact hn ((hM hu).symm.trans (hm.vanish hd.independent hd.distinct he x))
    obtain ⟨u,hu⟩ := hd.full (A.w i)
    have hh := hd.mono hd.origin hu
    rw [← hM hu,sub_zero,sub_zero,dot,hm i,mul_left_comm _ (A.m i),← mul_assoc,← add_mul] at hh
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right hh (A.projection_pos i)) hn.symm
  · intro p x hx
    obtain ⟨u,hu⟩ := Y.std_limit h hx
    rw [hM (show Y.Relation q T x u from ⟨p,hx,hu⟩)]
    exact hu
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Chart (A : Anchor B G) where
  map : Vec ≃L[ℝ] Vec
  fits : FitsTriple map.toContinuousLinearMap A.w A.m
  unit : (map (A.w 0)).1 = 1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem chart (A : Anchor B G) (Y : B.Drawing) : Nonempty (Chart A) := by
  obtain ⟨M,hm,hp,_⟩ := Y.linear_view A.standard
  let s := (M (A.w 0)).1
  let N := s⁻¹ • M
  have hN : FitsTriple N A.w A.m := hm.scale _
  have hs : 0 < s := hp 0
  have hh (i : Fin 3) : (N (A.w i)).1 = s⁻¹ * (M (A.w i)).1 := rfl
  have hne (i : Fin 3) : (N (A.w i)).1 ≠ 0 := by rw [hh]; exact (mul_pos (inv_pos.mpr hs) (hp i)).ne'
  have hb : Function.Bijective N.toLinearMap := hN.bijective (fun _ _ h => A.m_ne h) hne
  let C := (LinearEquiv.ofBijective N.toLinearMap hb).toContinuousLinearEquiv
  exact ⟨C,hN,(hh 0).trans (inv_mul_cancel₀ hs.ne')⟩
variable (C : Chart A)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def scale (Y : B.Drawing) (A : Anchor B G) (q : Index) (T : ℕ) : ℝ :=
  (Y.X (A.targetNode q T) - Y.origin q).1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def actual (Y : B.Drawing) (A : Anchor B G) (q : Index) (T : ℕ) (p : B.Node) : Vec :=
  Y.view q (Y.scale A q T) p
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem standard_ratio (A : Anchor B G) (q : Index) (T : ℕ) :
    (Y.std q T (A.targetNode q T)).1 = Y.scale A q T / Y.extent q T := by
  rw [std,view,Prod.smul_fst,smul_eq_mul,inv_mul_eq_div]
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem normalized (h : A.Prepared q T) :
    ∃ s : ℝ, 0 < s ∧ Tendsto (fun n => Y.scale A (q n) (T n) /
        Y.extent (q n) (T n)) U (𝓝 s) ∧
      ∀ {p : ℕ → B.Node} {x : Vec}, Tendsto (fun n => B.scaled (q n) (T n) (p n)) U (𝓝 x) →
        Tendsto (fun n => Y.std (q n) (T n) (p n)) U (𝓝 (s • C.map x)) := by
  obtain ⟨M,hm,hp,hM⟩ := Y.linear_view h
  let s := (M (A.w 0)).1
  refine ⟨s,hp 0,?_,?_⟩
  · simpa only [Y.standard_ratio] using (hM h.target_limit).fst_nhds
  · have hh : M = s • C.map.toContinuousLinearMap := by
      apply hm.agree (C.fits.scale s) (fun _ _ h => A.w_det h) (fun _ _ h => A.m_ne h)
        (i := 0)
      change s = s * (C.map (A.w 0)).1
      rw [C.unit,mul_one]
    intro p x hx
    have hu := hM hx
    rw [hh] at hu
    exact hu
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem scale_pos (h : A.Prepared q T) : ∀ᶠ n in U, 0 < Y.scale A (q n) (T n) := by
  obtain ⟨C⟩ := Y.chart A
  obtain ⟨s,hs,hh,_⟩ := Y.normalized C h
  filter_upwards [Y.positive h,(tendsto_order.mp hh).1 0 hs] with n hn hk
  rwa [lt_div_iff₀ hn,zero_mul] at hk
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem actual_limit (h : A.Prepared q T) {p : ℕ → B.Node} {x : Vec}
    (hx : Tendsto (fun n => B.scaled (q n) (T n) (p n)) U (𝓝 x)) :
    Tendsto (fun n => Y.actual A (q n) (T n) (p n)) U (𝓝 (C.map x)) := by
  obtain ⟨s,hs,hh,hM⟩ := Y.normalized C h
  have he := (hh.inv₀ hs.ne').smul (hM hx)
  rw [inv_smul_smul₀ hs.ne'] at he
  apply he.congr'
  filter_upwards [Y.positive h] with n hn
  unfold std view actual
  rw [inv_div, smul_smul, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hn.ne', one_mul]
  rfl
end Drawing
end Rooted
end OrchardTriple.FiniteRank
end
end SourceFiniteScale
section SourceFiniteConverse
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem unique_test {a x : Vec} {b : ℝ} (C : Vec ≃L[ℝ] Vec)
    (h : ∀ e : Vec, 0 ≤ dot e (b • (x + C e) - a)) :
    a = b • x := by
  let v := a - b • x
  have hh : 0 ≤ dot v (b • (x + C 0) - a) := by
    have hid : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hl : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
      simpa using hid.smul (tendsto_const_nhds (x := v))
    apply ge_of_tendsto (tendsto_dot (tendsto_const_nhds (x := v))
      (((C.continuous.tendsto 0 |>.comp hl).const_add x |>.const_smul b).sub_const a))
    have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    filter_upwards [ht] with t hp
    have hm := h (t • v)
    rw [dot_left_scale] at hm
    exact nonneg_of_mul_nonneg_right hm hp
  rw [map_zero,add_zero,← neg_sub a (b • x)] at hh
  change 0 ≤ dot v (-v) at hh
  by_contra he
  have hp := dot_self_pos (show v ≠ 0 from sub_ne_zero.mpr he)
  simp only [dot,Prod.fst_neg,Prod.snd_neg,mul_neg] at hh hp
  linarith only [hh,hp]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem tested_limit {u : ℕ → Vec} {x : Vec} (C : Vec ≃L[ℝ] Vec)
    (h : ∀ e : Vec, ∃ d f : ℕ → Vec, Tendsto d U (𝓝 e) ∧ Tendsto f U (𝓝 (x + C e)) ∧
      ∀ᶠ n in U, 0 ≤ dot (d n) (f n - u n)) :
    Tendsto u U (𝓝 x) := by
  let c := fun n => (1+l1 (u n))⁻¹
  let v := fun n => c n • u n
  have hc (n) : 0 < c n := inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos (l1_nonneg _))
  have he (n) : l1 (v n) + c n = 1 := by
    unfold v
    rw [l1_scale,abs_of_pos (hc n),add_comm,mul_comm]
    unfold c
    have hh := l1_nonneg (u n)
    field_simp
  have hb : Tendsto c U (𝓝 (limit c)) := by
    apply limit_nonneg (M := 1) (fun n => (hc n).le)
    intro n
    linarith only [he n,l1_nonneg (v n)]
  have ha : Tendsto v U (𝓝 (limit v)) := by
    apply vec_limit (K := 1)
    exact .of_forall fun n => by linarith only [he n,hc n]
  have hx : limit v = limit c • x := by
    apply unique_test C
    intro e
    obtain ⟨d,f,hd,hf,hh⟩ := h e
    apply ge_of_tendsto (tendsto_dot hd ((hb.smul hf).sub ha))
    filter_upwards [hh] with n hn
    unfold v
    rw [← smul_sub,dot_right_scale]
    exact mul_nonneg (hc n).le hn
  have hn : limit c ≠ 0 := by
    have hh : l1 (limit v) + limit c = 1 :=
      tendsto_nhds_unique_of_eventuallyEq ((tendsto_l1 ha).add hb)
        tendsto_const_nhds (.of_forall he)
    intro hz
    rw [hx,hz,zero_smul,l1_zero,add_zero] at hh
    exact zero_ne_one hh
  have hu := (hb.inv₀ hn).smul ha
  rw [hx,inv_smul_smul₀ hn] at hu
  exact hu.congr' (.of_forall fun n => inv_smul_smul₀ (hc n).ne' _)
namespace Rooted.Drawing
variable {L a δ : ℝ} {S : Patches L a δ} {B : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {A : Anchor B G}
    {q : ℕ → Index} {T : ℕ → ℕ} (Y : B.Drawing) (C : Chart A)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Ordered (Y : B.Drawing) (A : Anchor B G) (q : Index) (T : ℕ) (u x : Vec) : Prop :=
  ∀ p : B.Node, 0 ≤ dot (Y.actual A q T p - x) (B.scaled q T p - u)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem ordered_node (A : Anchor B G) (q : Index) {T : ℕ}
    (ht : 0 < (T : ℝ)) (hs : 0 < Y.scale A q T) (p : B.Node) :
    Y.Ordered A q T (B.scaled q T p) (Y.actual A q T p) := by
  intro z
  have hm := Y.view_monotone q ht hs p z
  unfold actual
  simpa only [dot, mul_comm] using hm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem converse (h : A.Prepared q T) {u x : ℕ → Vec} {y : Vec}
    (hx : Tendsto x U (𝓝 y))
    (hu : ∀ᶠ n in U, Y.Ordered A (q n) (T n) (u n) (x n)) :
    Tendsto u U (𝓝 (C.map.symm y)) := by
  apply tested_limit C.map.symm
  intro e
  obtain ⟨Z⟩ := h.sample_at (C.map.symm y + C.map.symm e)
  have he := (Y.actual_limit C h Z.atTarget).sub hx
  rw [map_add,ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel_left] at he
  exact ⟨_,_,he,Z.atTarget,hu.mono fun n hn => hn (Z.node n)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem from_actual (h : A.Prepared q T) {p : ℕ → B.Node} {y : Vec}
    (hy : Tendsto (fun n => Y.actual A (q n) (T n) (p n)) U (𝓝 y)) :
    Tendsto (fun n => B.scaled (q n) (T n) (p n)) U (𝓝 (C.map.symm y)) :=
  Y.converse C h hy ((h.positive.and (Y.scale_pos h)).mono fun n hn =>
    Y.ordered_node A (q n) hn.1 hn.2 (p n))
end Rooted.Drawing
end OrchardTriple.FiniteRank
end
end SourceFiniteConverse
section SourceFiniteDilation
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Rooted
variable {L a δ : ℝ} {S : Patches L a δ} {B : Rooted S}
namespace Drawing
variable {D : S.Data} {G : Schedule D.tests} {A : Anchor B G}
    {q : ℕ → Index} {T : ℕ → ℕ} (Y : B.Drawing) (C : Chart A)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem scale_ratio (h : A.Prepared q T) (t : ℕ) (ht : 0 < t) :
    Tendsto (fun n => Y.scale A (q n) (t*T n) / Y.scale A (q n) (T n)) U (𝓝 (t:ℝ)) := by
  obtain ⟨C⟩ := Y.chart A
  have hh := h.larger (T' := fun n => t * T n)
    (.of_forall fun _ => Nat.le_mul_of_pos_left _ ht)
  let p := fun n => A.targetNode (q n) (t*T n)
  have he : Tendsto (fun n => B.scaled (q n) (T n) (p n)) U (𝓝 ((t : ℝ) • A.w 0)) := by
    apply (hh.target_limit.const_smul (t : ℝ)).congr'
    exact .of_forall fun n => by
      dsimp only [scaled]
      rw [Nat.cast_mul,smul_smul,mul_inv,mul_inv_cancel_left₀ (by positivity : (t:ℝ) ≠ 0)]
  have hl := (Y.actual_limit C h he).fst_nhds
  rw [map_smul,Prod.smul_fst,smul_eq_mul,C.unit,mul_one] at hl
  apply hl.congr'
  exact .of_forall fun n => by
    dsimp only [actual,view,Prod.smul_fst,smul_eq_mul]
    rw [inv_mul_eq_div]
    rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem linear_scale (A : Anchor B G) (t : ℕ) (ht : 0 < t) :
    Tendsto (fun n => Y.scale A (0,0) (t*n) / Y.scale A (0,0) n) atTop (𝓝 (t:ℝ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  apply A.global (fun q n => dist (Y.scale A q (t*n) / Y.scale A q n) (t:ℝ) < ε)
  exact fun q T h => Metric.tendsto_nhds.mp (Y.scale_ratio h t ht) _ hε
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem fixed_rank (B : Rooted S) (p : B.Node) :
    Tendsto (fun n : ℕ => B.scaled (0,0) n p) U (𝓝 0) := by
  have hh : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) U (𝓝 0) :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).mono_left U_le).inv_tendsto_atTop
  simpa only [zero_smul,scaled] using hh.smul_const (B.cellPoint p - indexReal (0,0))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem inv_scale (A : Anchor B G) :
    Tendsto (fun n => (Y.scale A (0,0) n)⁻¹) U (𝓝 0) := by
  obtain ⟨C⟩ := Y.chart A
  obtain ⟨p,hp⟩ := Y.nonzero
  have hh := tendsto_l1 (Y.actual_limit C A.standard (fixed_rank B p))
  rw [map_zero,l1_zero] at hh
  have hl := hh.div_const (l1 (Y.X p))
  rw [zero_div] at hl
  apply hl.congr'
  filter_upwards [Y.scale_pos A.standard] with n hn
  change 0 < Y.scale A (0,0) n at hn
  change l1 (Y.actual A (0,0) n p) / l1 (Y.X p) = _
  rw [actual,view,Y.origin_zero,sub_zero,l1_scale,abs_of_pos (inv_pos.mpr hn),
    mul_div_cancel_right₀ _ (l1_pos hp).ne']
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem bounded_zero (A : Anchor B G) {p : ℕ → B.Node} {K : ℝ}
    (h : ∀ᶠ n in U, l1 (Y.X (p n)) ≤ K) :
    Tendsto (fun n => Y.actual A (0,0) n (p n)) U (𝓝 0) := by
  have he := (Y.inv_scale A).abs.mul_const K
  rw [abs_zero,zero_mul] at he
  apply tendsto_of_l1
  intro ε hε
  filter_upwards [h,(tendsto_order.mp he).2 _ hε] with n hn hk
  rw [sub_zero,actual,view,Y.origin_zero,sub_zero,l1_scale]
  exact (mul_le_mul_of_nonneg_left hn (abs_nonneg _)).trans hk.le
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include C in
theorem proper (K : ℝ) : {p | l1 (Y.X p) ≤ K}.Finite := by
  by_contra he
  have hh (n : ℕ) : ∃ p, l1 (Y.X p) ≤ K ∧ (n:ℝ) < B.radius (0,0) p := by
    by_contra! h
    exact he ((B.finite_radius (0,0) n).subset fun x hx => h _ hx)
  choose p hp hu using hh
  have hl := tendsto_rad (Y.from_actual C A.standard (p := p) (y := 0)
    (Y.bounded_zero A (.of_forall hp)))
  rw [map_zero,rad_zero] at hl
  obtain ⟨n,hn,hh⟩ := (A.standard.positive.and ((tendsto_order.mp hl).2 _ one_pos)).exists
  change 0 < (n : ℝ) at hn
  change rad (B.scaled (0,0) n (p n)) < 1 at hh
  rw [B.scaled_rad _ hn,div_lt_one hn] at hh
  exact (hu n).not_ge hh.le
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include C in
theorem nearest_exists (x : Vec) : ∃ p, ∀ z, rad (Y.X p - x) ≤ rad (Y.X z - x) := by
  let f := fun p => rad (Y.X p - x)
  have hf (t : ℝ) : {p | f p ≤ t}.Finite := by
    apply (Y.proper C (2*t+l1 x)).subset
    intro p hp
    have hh := l1_add (Y.X p - x) x
    rw [sub_add_cancel] at hh
    exact hh.trans (add_le_add_left ((l1_le_rad _).trans (mul_le_mul_of_nonneg_left hp
      (by norm_num : (0:ℝ) ≤ 2))) _)
  obtain ⟨p,_,he⟩ := least_cost f hf (fun _ => True) ⟨B.center,trivial⟩
  exact ⟨p,fun z => he z trivial⟩
end Drawing
end Rooted
end OrchardTriple.FiniteRank
end
end SourceFiniteDilation
section SourceFiniteAssign
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Rooted
variable {L a δ : ℝ} {S : Patches L a δ} {B : Rooted S}
namespace Drawing
variable {D : S.Data} {G : Schedule D.tests} {A : Anchor B G}
    {q : ℕ → Index} {T : ℕ → ℕ} (Y : B.Drawing) (C : Chart A)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def scaledPoint (Y : B.Drawing) (A : Anchor B G) (q : Index) (T : ℕ) (u : Vec) : Vec :=
  (Y.scale A q T)⁻¹ • (u - Y.origin q)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Near (p : B.Node) (u : Vec) : Prop := ∀ z, rad (Y.X p - u) ≤ rad (Y.X z - u)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem near_self (p : B.Node) : Y.Near p (Y.X p) := by
  intro z
  rw [sub_self,rad_zero]
  exact rad_nonneg _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def assignPoint (u : Vec) : B.Node := (Y.nearest_exists C u).choose
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem assigned_near (u : Vec) : Y.Near (Y.assignPoint C u) u :=
  (Y.nearest_exists C u).choose_spec
variable {Y}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Near.normalized {u : Vec} {p : B.Node} (h : Y.Near p u)
    (A : Anchor B G) (q : Index) (T : ℕ) (z : B.Node) :
    rad (Y.actual A q T p - Y.scaledPoint A q T u) ≤
      rad (Y.actual A q T z - Y.scaledPoint A q T u) := by
  simp only [actual,view,scaledPoint,← smul_sub,sub_sub_sub_cancel_right,rad_scale]
  exact mul_le_mul_of_nonneg_left (h z) (abs_nonneg _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem near_dot {x y u : Vec} (h : rad (x-u) ≤ rad (y-u)) :
    0 ≤ dot (y-x) (y-u) := by
  have he : 2*dot (y-x) (y-u) = rad (y-u)^2 - rad (x-u)^2 + dot (y-x) (y-x) := by
    rw [rad_sq,rad_sq]
    simp [dot]
    ring
  nlinarith only [he,h,rad_nonneg (x-u),dot_self_nonneg (y-x)]
variable (Y) {p : ℕ → B.Node} {u : ℕ → Vec} {y : Vec}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem near_limit (h : A.Prepared q T) (hu : ∀ᶠ n in U, Y.Near (p n) (u n))
    (hl : Tendsto (fun n => Y.scaledPoint A (q n) (T n) (u n)) U (𝓝 y)) :
    Tendsto (fun n => Y.actual A (q n) (T n) (p n)) U (𝓝 y) := by
  obtain ⟨C⟩ := Y.chart A
  obtain ⟨Z⟩ := h.sample_at (C.map.symm y)
  have he := Y.actual_limit C h Z.atTarget
  rw [ContinuousLinearEquiv.apply_symm_apply] at he
  let V := fun n => Y.scaledPoint A (q n) (T n) (u n)
  let W := fun n => Y.actual A (q n) (T n)
  have hz : Tendsto (fun n => 2 * rad (W n (Z.node n) - V n) + l1 (V n - y)) U (𝓝 0) := by
    simpa only [sub_self,rad_zero,l1_zero,mul_zero,zero_add] using
      ((tendsto_rad (he.sub hl)).const_mul 2).add (tendsto_l1 (hl.sub_const y))
  apply tendsto_of_l1
  intro ε hε
  filter_upwards [hu,(tendsto_order.mp hz).2 _ hε] with n hn hk
  apply le_trans (l1_triangle _ (V n) _) (le_trans _ hk.le)
  exact add_le_add_left ((l1_le_rad _).trans (mul_le_mul_of_nonneg_left
    (hn.normalized A (q n) (T n) (Z.node n)) (by norm_num))) _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem from_near (h : A.Prepared q T) (hu : ∀ᶠ n in U, Y.Near (p n) (u n))
    (hl : Tendsto (fun n => Y.actual A (q n) (T n) (p n)) U (𝓝 y)) :
    Tendsto (fun n => Y.scaledPoint A (q n) (T n) (u n)) U (𝓝 y) := by
  obtain ⟨C⟩ := Y.chart A
  apply tested_limit (ContinuousLinearEquiv.refl ℝ Vec)
  intro e
  obtain ⟨Z⟩ := h.sample_at (C.map.symm (y+e))
  have he := Y.actual_limit C h Z.atTarget
  rw [ContinuousLinearEquiv.apply_symm_apply] at he
  have hh := he.sub hl
  rw [add_sub_cancel_left] at hh
  exact ⟨_,_,hh,he,hu.mono fun n hn => near_dot (hn.normalized A (q n) (T n) (Z.node n))⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rank_box {K : ℕ} (h : A.Prepared q T)
    (hp : ∀ᶠ n in U, (p n).val ∈ box (q n) (K*T n)) :
    ∃ x, Tendsto (fun n => B.scaled (q n) (T n) (p n)) U (𝓝 x) := by
  refine ⟨_, vec_limit (K := 2*K + 1) ?_⟩
  filter_upwards [h.positive, hp, (tendsto_order.mp h.mesh_small).2 _ one_pos] with n ht hn hk
  let v := (T n : ℝ)⁻¹ • indexReal ((p n).val - q n)
  have he : l1 (B.scaled (q n) (T n) (p n) - v) ≤ 1 :=
    (B.scaled_error _ ht _).trans hk.le
  have hh := l1_add (B.scaled (q n) (T n) (p n) - v) v
  rw [sub_add_cancel,add_comm] at hh
  apply hh.trans (add_le_add _ he)
  unfold v
  rw [l1_scale,abs_of_pos (inv_pos.mpr ht),inv_mul_eq_div,indexReal_sub,div_le_iff₀ ht]
  simpa only [Nat.cast_mul,mul_assoc] using index_bound hn
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem index_limit (h : A.Prepared q T)
    (hp : Tendsto (fun n => B.scaled (q n) (T n) (p n)) U (𝓝 y)) :
    Tendsto (fun n => (T n : ℝ)⁻¹ • C.map (indexReal ((p n).val-q n))) U (𝓝 (C.map y)) := by
  have he : Tendsto (fun n => B.scaled (q n) (T n) (p n) -
      (T n : ℝ)⁻¹ • indexReal ((p n).val-q n)) U (𝓝 0) := by
    apply tendsto_of_l1
    intro ε hε
    filter_upwards [h.positive,(tendsto_order.mp h.mesh_small).2 _ hε] with n hn ht
    rw [sub_zero]
    exact (B.scaled_error _ hn _).trans ht.le
  have hh := (C.map.continuous.tendsto (y-0)).comp (hp.sub he)
  simpa only [Function.comp_def,sub_sub_cancel,sub_zero,map_smul] using hh
end Drawing
end Rooted
end OrchardTriple.FiniteRank
end
end SourceFiniteAssign
section SourceFiniteAccurate
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Rooted
variable {L a δ : ℝ} {S : Patches L a δ} {B : Rooted S}
namespace Drawing
variable {D : S.Data} {G : Schedule D.tests} {A : Anchor B G}
    {q : ℕ → Index} {T : ℕ → ℕ} (Y : B.Drawing) (C : Chart A)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem compare (h : A.Prepared q T) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in U, ∀ (p : B.Node) (x : Vec), Y.Near p x →
      p.val ∈ box (q n) (K*T n) ∨ l1 (Y.scaledPoint A (q n) (T n) x) ≤ K →
      l1 (Y.scaledPoint A (q n) (T n) x -
        (T n : ℝ)⁻¹ • C.map (indexReal (p.val-q n))) ≤ ε := by
  by_contra he
  let Z := fun n (z : B.Node × Vec) => Y.Near z.1 z.2 ∧
    (z.1.val ∈ box (q n) (K*T n) ∨ l1 (Y.scaledPoint A (q n) (T n) z.2) ≤ K) ∧
      ¬ l1 (Y.scaledPoint A (q n) (T n) z.2 -
        (T n : ℝ)⁻¹ • C.map (indexReal (z.1.val-q n))) ≤ ε
  let p := fun n => (Classical.epsilon (Z n)).1
  let u := fun n => (Classical.epsilon (Z n)).2
  have hh : ∀ᶠ n in U, Z n (p n,u n) := by
    filter_upwards [Ultrafilter.eventually_not.mpr he] with n hn
    push Not at hn
    obtain ⟨p,x,hp,hx,hz⟩ := hn
    exact Classical.epsilon_spec (p := Z n) ⟨(p,x),hp,hx,hz.not_ge⟩
  have hu : ∀ᶠ n in U, Y.Near (p n) (u n) := hh.mono fun _ hn => hn.1
  have hv : ∃ y,
      Tendsto (fun n => Y.scaledPoint A (q n) (T n) (u n)) U (𝓝 y) ∧
      Tendsto (fun n => B.scaled (q n) (T n) (p n)) U (𝓝 (C.map.symm y)) := by
    rcases Ultrafilter.eventually_or.mp (hh.mono fun _ hn => hn.2.1) with hk | hk
    · obtain ⟨x,hx⟩ := rank_box h (p := p) hk
      refine ⟨_,Y.from_near h hu (Y.actual_limit C h hx),?_⟩
      rwa [ContinuousLinearEquiv.symm_apply_apply]
    · have he := vec_limit (x := fun n => Y.scaledPoint A (q n) (T n) (u n)) hk
      exact ⟨_,he,Y.from_actual C h (Y.near_limit h hu he)⟩
  obtain ⟨y,hy,hv⟩ := hv
  have hs := tendsto_l1 (hy.sub (index_limit C h hv))
  rw [ContinuousLinearEquiv.apply_symm_apply,sub_self,l1_zero] at hs
  obtain ⟨n,hn,hk⟩ := (hh.and ((tendsto_order.mp hs).2 _ hε)).exists
  exact hn.2.2 hk.le
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def hit (i j : B.Carrier) : Vec :=
  let x := (Y.offset j - Y.offset i)/(B.slope i - B.slope j)
  (x,B.slope i*x+Y.offset i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def physical : B.Physical D where
  good := A.rich.good
  A := C.map
  X := Y.X
  offset := Y.offset
  blowup := Y.blowup
  incident := Y.incident
  origin := Y.origin
  scale := Y.scale A
  assign i j := (Y.assignPoint C (Y.hit i j)).val
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem prepared_accurate (h : A.Prepared q T) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in U, (Y.physical C).Accurate (q n) (T n) K ε := by
  filter_upwards [Y.scale_pos h,Y.compare C h K hε] with n hs he
  exact ⟨hs, fun p => he p _ (Y.near_self p),
    fun i j _ => he _ _ (Y.assigned_near C (Y.hit i j))⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem global_accurate (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (Y.physical C).Accurate (0,0) n K ε :=
  A.global (fun q n => (Y.physical C).Accurate q n K ε)
    fun _ _ h => Y.prepared_accurate C h K hε
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem typical_accurate (J K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in typical J, (Y.physical C).Accurate t.2.2 t.1 K ε :=
  A.localCenters (fun q n => (Y.physical C).Accurate q n K ε)
    (fun _ _ h => Y.prepared_accurate C h K hε) J
end Drawing
end Rooted
end OrchardTriple.FiniteRank
end
end SourceFiniteAccurate
section SourceFiniteGeometry
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Rooted
variable {L a δ : ℝ} {S : Patches L a δ} {B : Rooted S}
namespace Drawing
variable {D : S.Data} {G : Schedule D.tests} {A : Anchor B G}
    {q : ℕ → Index} {T : ℕ → ℕ} (Y : B.Drawing) (C : Chart A)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem route_limit (A : Anchor B G) (l : B.Carrier) :
    Tendsto (fun n : ℕ => B.scaled (0,0) n (A.route.point (B.rep l) n)) U
      (𝓝 (B.dir D l)) := by
  let i := B.rep l
  have hh := (A.route.motionPlus A.rich.good (B.rep l)).mono_left U_le
  rw [B.carrier_rep] at hh
  have hu := (fixed_rank B i.1).add (hh.const_smul (mesh L a)⁻¹)
  rw [zero_add] at hu
  apply hu.congr'
  filter_upwards with n
  ext <;> simp only [scaled,cellPoint,i,Routing.slopeAt,Routing.atStep,Prod.smul_fst,
    Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,smul_eq_mul,Int.cast_natCast]
    <;> ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include Y in
theorem limit_mono (x : Vec) : 0 ≤ dot x (C.map x) := by
  have h := A.standard
  obtain ⟨Z⟩ := h.sample_at x
  have hs := Y.actual_limit C h Z.atTarget
  have hb := Y.actual_limit C h h.base_limit
  have he := tendsto_dot (Z.atTarget.sub h.base_limit) (hs.sub hb)
  rw [sub_zero,map_zero,sub_zero] at he
  apply ge_of_tendsto he
  filter_upwards [h.positive,Y.scale_pos h] with n hn hn'
  exact Y.view_monotone _ hn hn' _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem motion_slope (l : B.Carrier) :
    ((Y.physical C).tangent l).2 = B.slope l * ((Y.physical C).tangent l).1 := by
  let i := B.rep l
  have h := A.standard
  have hx := Y.actual_limit C h (route_limit A l)
  have hy := Y.actual_limit C h (fixed_rank B i.1)
  have hh := hx.sub hy
  rw [map_zero,sub_zero] at hh
  apply tendsto_nhds_unique_of_eventuallyEq hh.snd_nhds (hh.fst_nhds.const_mul (B.slope l))
  filter_upwards with n
  have hl := (A.route.point_label i n).symm
  have he := Y.view_incident (0,0) (Y.scale A (0,0) n) (p := i.1)
    (z := A.route.point i n) (i := i.2) (j := i.2) hl
  change B.atRole i.1 i.2 = _ at hl
  have hp : B.atRole i.1 i.2 = l := B.carrier_rep l
  rw [hp] at he
  exact he
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem speed_pos (l : B.Carrier) : 0 < (Y.physical C).speed l := by
  let u := B.dir D l
  let s := (Y.physical C).speed l
  have hh : (C.map u).2 = B.slope l * s := Y.motion_slope C l
  have hv := Y.limit_mono C u
  rw [dot,hh,show (C.map u).1 = s from rfl,mul_left_comm _ (B.slope l),← mul_assoc,← add_mul] at hv
  have hp : 2 ≤ u.1 + B.slope l * u.2 := A.projection l
  have hs : 0 ≤ s := nonneg_of_mul_nonneg_right hv (by linarith only [hp])
  apply hs.lt_of_ne
  intro he
  have hu : u = 0 := by
    apply C.map.injective
    rw [map_zero]
    exact Prod.ext he.symm (by rw [hh,← he,mul_zero]; rfl)
  rw [hu] at hp
  norm_num at hp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem op_bound (F : Vec ≃L[ℝ] Vec) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, l1 (F x) ≤ C*l1 x := by
  let N := ‖F.toContinuousLinearMap‖
  have hn : 0 ≤ N := norm_nonneg _
  refine ⟨2*(N+1),by positivity,fun x => ?_⟩
  apply le_trans (l1_le_norm _)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (F.toContinuousLinearMap.le_opNorm x).trans
    (mul_le_mul (le_add_of_nonneg_right zero_le_one) (norm_le_l1 x) (norm_nonneg _) (by positivity))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem speed_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ l, c ≤ (Y.physical C).speed l := by
  obtain ⟨M,hM,hm⟩ := op_bound C.map.symm
  have hL := (S.patch 0).L_pos
  refine ⟨2/((1+L)*(M*(1+L))),by positivity,fun l => ?_⟩
  let u := B.dir D l
  let s := (Y.physical C).speed l
  have hs : 0 < s := Y.speed_pos C l
  have ht : l1 (C.map u) ≤ (1+L)*s := by
    have hh : (C.map u).2 = B.slope l * s := Y.motion_slope C l
    have hx : (C.map u).1 = s := rfl
    rw [l1,hh,hx,abs_mul,abs_of_pos hs,add_mul,one_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (B.slope_bound _) hs.le) _
  have hu : 2 ≤ (1+L)*l1 u := by
    have hp : 2 ≤ dot (1,B.slope l) u := by
      simpa only [dot,one_mul] using A.projection l
    apply le_trans hp ((le_abs_self _).trans ((dot_bound _ _).trans _))
    apply mul_le_mul_of_nonneg_right _ (l1_nonneg _)
    rw [l1,abs_one]
    exact add_le_add_right (B.slope_bound l) _
  have hi := hm (C.map u)
  rw [ContinuousLinearEquiv.symm_apply_apply] at hi
  rw [div_le_iff₀ (by positivity),mul_comm,mul_assoc,mul_assoc]
  exact hu.trans (mul_le_mul_of_nonneg_left
    (hi.trans (mul_le_mul_of_nonneg_left ht hM.le)) (by positivity))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem speed_upper :
    ∃ c : ℝ, 0 < c ∧ ∀ l, B.live D l → (Y.physical C).speed l ≤ c := by
  obtain ⟨M,hM,hm⟩ := op_bound C.map
  have he := mesh_pos S
  have hp := S.threshold_pos
  refine ⟨M*((mesh L a)⁻¹ * (1/Patches.threshold L δ)),by positivity,fun l hl => ?_⟩
  apply le_trans (le_abs_self _) ((l1_x (C.map (B.dir D l))).trans ((hm _).trans _))
  apply mul_le_mul_of_nonneg_left _ hM.le
  rw [dir,l1_scale,abs_of_pos (inv_pos.mpr he)]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr he).le
  change |B.wx D l| + |B.wy D l| ≤ _
  linarith only [A.rich.good.live_bound hl]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem geometry : (Y.physical C).Geometry :=
  ⟨Y.origin_zero,Y.speed_pos C,fun l => Prod.ext rfl (Y.motion_slope C l),
    Y.speed_lower C,Y.speed_upper C,Y.linear_scale A,fun K _ hε => Y.global_accurate C K hε⟩
end Drawing
end Rooted
end OrchardTriple.FiniteRank
end
end SourceFiniteGeometry
end
section
section SourceFiniteFence
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Rooted
variable {L a δ : ℝ} {S : Patches L a δ} {B : Rooted S}
namespace Drawing
variable {D : S.Data} {G : Schedule D.tests} {A : Anchor B G}
    {q : ℕ → Index} {T : ℕ → ℕ} (Y : B.Drawing) (C : Chart A)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Fence (Y : B.Drawing) (A : Anchor B G) (q : Index) (T : ℕ) : Prop :=
  ∀ p : B.Node, p.val = q → ∀ (u : Vec) (b : ℝ), l1 u = 1 → |b| ≤ 1 →
    ¬ ∀ z : B.Node, 0 ≤ dot (Y.actual A q T z - Y.actual A q T p) (b • B.scaled q T z - u)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem at_center (h : A.Prepared q T) {p : ℕ → B.Node}
    (hp : ∀ᶠ n in U, (p n).val = q n) :
    Tendsto (fun n => B.scaled (q n) (T n) (p n)) U (𝓝 0) := by
  apply tendsto_of_l1
  intro ε hε
  filter_upwards [h.positive,hp,(tendsto_order.mp h.mesh_small).2 _ hε] with n ht hn hk
  rw [sub_zero,scaled,← hn,l1_scale,abs_of_pos (inv_pos.mpr ht),inv_mul_eq_div]
  exact (div_le_div_of_nonneg_right (B.cell_error _) ht.le).trans hk.le
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem prepared_fence (h : A.Prepared q T) : ∀ᶠ n in U, Y.Fence A (q n) (T n) := by
  obtain ⟨C⟩ := Y.chart A
  by_contra he
  let E := fun n (v : B.Node × Vec × ℝ) => v.1.val = q n ∧ l1 v.2.1 = 1 ∧ |v.2.2| ≤ 1 ∧
    ∀ z : B.Node, 0 ≤ dot (Y.actual A (q n) (T n) z - Y.actual A (q n) (T n) v.1)
      (v.2.2 • B.scaled (q n) (T n) z - v.2.1)
  let v := fun n => Classical.epsilon (E n)
  let p := fun n => (v n).1
  let u := fun n => (v n).2.1
  let b := fun n => (v n).2.2
  have hh : ∀ᶠ n in U, E n (v n) := by
    filter_upwards [Ultrafilter.eventually_not.mpr he] with n hn
    unfold Fence at hn
    push Not at hn
    obtain ⟨p,hp,u,b,hu,hb,hv⟩ := hn
    exact Classical.epsilon_spec (p := E n) ⟨(p,u,b),hp,hu,hb,hv⟩
  have hp := Y.actual_limit C h (at_center (p := p) h (hh.mono fun _ hn => hn.1))
  rw [map_zero] at hp
  have hu := vec_limit (x := u) (hh.mono fun _ hn => hn.2.1.le)
  have hb := limit_bounded (f := b) (hh.mono fun _ hn => hn.2.2.1)
  have hz : limit u = limit b • (0 : Vec) := by
    apply unique_test C.map.symm
    intro e
    rw [zero_add]
    obtain ⟨Z⟩ := h.sample_at (C.map.symm e)
    have he := (Y.actual_limit C h Z.atTarget).sub hp
    rw [ContinuousLinearEquiv.apply_symm_apply,sub_zero] at he
    apply ge_of_tendsto (tendsto_dot he ((hb.smul Z.atTarget).sub hu))
    exact hh.mono fun n hn => hn.2.2.2 (Z.node n)
  have hu' : l1 (limit u) = 1 := tendsto_nhds_unique_of_eventuallyEq
    (tendsto_l1 hu) tendsto_const_nhds (hh.mono fun _ hn => hn.2.1)
  rw [hz,smul_zero,l1_zero] at hu'
  exact zero_ne_one hu'
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem typical_fence (A : Anchor B G) (K : ℕ) :
    ∀ᶠ t in typical K, (0:ℝ) < t.1 ∧ 0 < Y.scale A t.2.2 t.1 ∧ Y.Fence A t.2.2 t.1 :=
  A.localCenters (fun q T => (0:ℝ) < T ∧ 0 < Y.scale A q T ∧ Y.Fence A q T)
    (fun _ _ h => h.positive.and ((Y.scale_pos h).and (Y.prepared_fence h))) K
end Drawing
end Rooted
end OrchardTriple.FiniteRank
end
end SourceFiniteFence
section SourceFiniteTracePoint
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Rooted
variable {L a δ : ℝ} {S : Patches L a δ} (B : Rooted S)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def evalPoint (l : B.Carrier) (p : B.Node) (n : ℕ) : Vec :=
  (S.patch n).site (B.labelSeq l n) (B.raw p n).1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def evalView (s : ℕ → ℝ) (l : B.Carrier) (p : B.Node) (n : ℕ) : Vec :=
  magnify (B.raw B.center n) (s n) (B.evalPoint l p n)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def evalRank (l : B.Carrier) (p : B.Node) (n : ℕ) : Vec :=
  (S.patch n).rank (B.evalPoint l p n)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem eval_scaled (s : ℕ → ℝ) (l : B.Carrier) (p : B.Node) (n : ℕ) :
    B.evalView s l p n = (s n)⁻¹ • (B.evalPoint l p n - B.raw B.center n) := by
  ext <;> simp [evalView,magnify,inv_mul_eq_div]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem eval_mono {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (l : B.Carrier) (p z : B.Node) (n : ℕ) :
    0 ≤ dot (B.rawView s z n - B.evalView s l p n) (B.rank z n - B.evalRank l p n) := by
  rw [raw_scaled,eval_scaled,← smul_sub,sub_sub_sub_cancel_right,dot_left_scale]
  apply mul_nonneg (inv_pos.mpr (hs n)).le
  rw [show ∀ x y, dot x y = dot y x from fun x y => by simp only [dot, mul_comm]]
  exact le_trans (mul_nonneg (S.patch n).n_nonneg
    (add_nonneg (sq_nonneg _) (sq_nonneg _))) ((S.patch n).strong (B.evalPoint l p n) _
    ((S.patch n).horiz _ (B.z_mem p n)) ((S.patch n).horiz _ (B.z_mem z n)))
namespace Drawing
variable {B} (Y : B.Drawing)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem eval_limit {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (ht : Tendsto s U (𝓝 0))
    (hX : ∀ p, Tendsto (B.rawView s p) U (𝓝 (Y.X p)))
    {p : B.Node} {l : B.Carrier} (h : (Y.X p).2 = B.slope l * (Y.X p).1 + Y.offset l) :
    Tendsto (B.evalView s l p) U (𝓝 (Y.X p)) := by
  let z := (B.rep l).1
  let m := fun n => (S.patch n).slope (B.labelSeq l n) (B.raw z n).1
  have hm : Tendsto m U (𝓝 (B.slope l)) := by
    have hh := B.label_slope (B.rep l).1 (B.rep l).2
    have he : B.atRole (B.rep l).1 (B.rep l).2 = l := B.carrier_rep l
    rw [he] at hh
    exact hh
  let dx := fun n => ((B.raw p n).1 - (B.raw z n).1)/s n
  let dy := fun n => ((B.evalPoint l p n).2 - (B.raw z n).2)/s n
  have hx : Tendsto dx U (𝓝 ((Y.X p).1 - (Y.X z).1)) := by
    simpa only [rawView,magnify,← sub_div,sub_sub_sub_cancel_right] using
      (hX p).fst_nhds.sub (hX z).fst_nhds
  have hb := (ht.const_mul L).mul (hx.pow 2)
  rw [mul_zero,zero_mul] at hb
  have hy : Tendsto dy U (𝓝 (B.slope l * ((Y.X p).1 - (Y.X z).1))) := by
    apply Anchor.close_real (hm.mul hx) hb
    filter_upwards [B.finite_incident (B.incident_rep l)] with n hn
    have hh := (S.patch n).taylor _ (B.label_mem l n)
      (B.raw z n).1 (B.raw p n).1 ((S.patch n).horiz _ (B.z_mem z n))
      ((S.patch n).horiz _ (B.z_mem p n))
    change (S.patch n).graph (B.labelSeq l n) (B.raw z n).1 = (B.raw z n).2 at hn
    rw [hn] at hh
    dsimp only [dy,dx,m,evalPoint,GraphPatch.site]
    rw [← mul_div_assoc,← sub_div,abs_div,abs_of_pos (hs n)]
    exact (div_le_div_of_nonneg_right hh (hs n).le).trans (le_of_eq (by
      have hh := hs n
      field_simp))
  have hv := hy.add (hX z).snd_nhds
  have he : B.slope l * ((Y.X p).1 - (Y.X z).1) + (Y.X z).2 = (Y.X p).2 := by
    rw [h,offset]
    unfold z
    ring
  rw [he] at hv
  have hk : Tendsto (fun n => (B.evalView s l p n).2) U (𝓝 (Y.X p).2) := by
    simpa only [dy,rawView,magnify,← add_div,sub_add_sub_cancel,evalView] using hv
  exact (hX p).fst_nhds.prodMk_nhds hk
end Drawing
end Rooted
end OrchardTriple.FiniteRank
end
end SourceFiniteTracePoint
section SourceFiniteTraceRank
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Rooted
variable {L a δ : ℝ} {S : Patches L a δ} (B : Rooted S)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def rawAt (q : Index) (n : ℕ) : Vec := lattice (mesh L a) (B.base n + q)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rank_scaled (q : Index) {T : ℕ} (_ht : 0 < (T : ℝ)) (z : B.Node) :
    Tendsto (fun n => (mesh L a * (T : ℝ))⁻¹ • (B.rank z n - B.rawAt q n)) U
      (𝓝 (B.scaled q T z)) := by
  have he : B.scaled q T z =
      (mesh L a * (T : ℝ))⁻¹ • (B.u z - lattice (mesh L a) q) := by
    have hh : lattice (mesh L a) q = mesh L a • indexReal q := rfl
    rw [scaled,cellPoint,hh,mul_inv, mul_comm,← smul_smul, smul_sub (mesh L a)⁻¹,
      inv_smul_smul₀ (mesh_pos S).ne']
  rw [he]
  have hx := ((B.rank_limit z).sub_const (lattice (mesh L a) q)).const_smul
    (mesh L a * (T : ℝ))⁻¹
  simpa only [localRank,rawAt,lattice_add,sub_sub] using hx
namespace Drawing
variable {B} {D : S.Data} {G : Schedule D.tests} {A : Anchor B G}
    {Y : B.Drawing} {T : ℕ} {p : B.Node}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Fence.visible (hf : Y.Fence A p T) (ht : 0 < (T : ℝ)) (hs : 0 < Y.scale A p T)
    {l : B.Carrier} (h : (Y.X p).2 = B.slope l * (Y.X p).1 + Y.offset l) :
    ∀ᶠ n in U, (S.patch n).near (mesh L a) (mesh L a*T) (B.labelSeq l n) (B.base n + p) := by
  obtain ⟨s,hpos,hlim,hX⟩ := Y.source
  let t := mesh L a * (T:ℝ)
  let d := fun n => B.evalRank l p n - B.rawAt p n
  let c := fun n => (l1 (d n))⁻¹
  let b := fun n => c n * t
  let u := fun n => c n • d n
  have hp : 0 < t := mul_pos (mesh_pos S) ht
  by_contra he
  have hd : ∀ᶠ n in U, t < l1 (d n) := by
    filter_upwards [Ultrafilter.eventually_not.mpr he] with n hn
    exact lt_of_not_ge fun hk => hn ⟨_,(S.patch n).horiz _ (B.z_mem p n),hk⟩
  have hc : ∀ᶠ n in U, 0 < c n := hd.mono fun _ hn => inv_pos.mpr (hp.trans hn)
  have heq : ∀ᶠ n in U, l1 (u n) = 1 := by
    filter_upwards [hc,hd] with n hn hk
    unfold u
    rw [l1_scale,abs_of_pos hn]
    exact inv_mul_cancel₀ (hp.trans hk).ne'
  have hb : ∀ᶠ n in U, |b n| ≤ 1 := by
    filter_upwards [hd,hc] with n hn hk
    unfold b
    rw [abs_of_pos (mul_pos hk hp)]
    unfold c
    rw [inv_mul_eq_div,div_le_one (hp.trans hn)]
    exact hn.le
  have hu := vec_limit (heq.mono fun _ hn => hn.le)
  have hv := limit_bounded hb
  apply hf p rfl (limit u) (limit b)
    (tendsto_nhds_unique_of_eventuallyEq (tendsto_l1 hu) tendsto_const_nhds heq)
    (le_of_tendsto hv.abs hb)
  intro z
  have hw := (hX z).sub (Y.eval_limit hpos hlim hX h)
  have hx := hw.const_smul (Y.scale A p T)⁻¹
  have hr := (hv.smul (B.rank_scaled p ht z)).sub hu
  have hl := tendsto_dot hx hr
  have hy : Y.actual A p T z - Y.actual A p T p =
      (Y.scale A p T)⁻¹ • (Y.X z - Y.X p) := by
    rw [actual,actual,view,view,← smul_sub,sub_sub_sub_cancel_right]
  rw [hy]
  apply ge_of_tendsto hl
  filter_upwards [hc] with n hn
  change 0 ≤ dot ((Y.scale A p T)⁻¹ • (B.rawView s z n - B.evalView s l p n))
    ((c n * t) • t⁻¹ • (B.rank z n - B.rawAt p n) -
      c n • (B.evalRank l p n - B.rawAt p n))
  rw [smul_smul,mul_assoc,mul_inv_cancel₀ hp.ne',mul_one,← smul_sub,
    sub_sub_sub_cancel_right,dot_left_scale,dot_right_scale]
  exact mul_nonneg (inv_pos.mpr hs).le (mul_nonneg hn.le (B.eval_mono hpos l p z n))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Fence.count (hf : Y.Fence A p T) (ht : 0 < (T : ℝ)) (hs : 0 < Y.scale A p T)
    (I : Finset B.Carrier)
    (h : ∀ l ∈ I, (Y.X p).2 = B.slope l * (Y.X p).1 + Y.offset l) :
    ∀ᶠ n in U, I.card ≤ (S.patch n).visible (mesh L a) (mesh L a*T)
      ((S.patch n).siteIndex (B.z p n)) := by
  have hv := (eventually_all_finite I.finite_toSet).mpr fun l hl => hf.visible ht hs (h l hl)
  have hi : ∀ᶠ n in U, Set.InjOn (fun l => B.labelSeq l n) (↑I : Set B.Carrier) := by
    have he (l k : B.Carrier) : ∀ᶠ n in U, B.labelSeq l n = B.labelSeq k n → l = k := by
      by_cases hh : l = k
      · exact .of_forall fun _ _ => hh
      · exact (B.label_distinct hh).mono fun _ hn he => (hn he).elim
    filter_upwards [(eventually_all_finite I.finite_toSet).mpr fun l _ =>
      (eventually_all_finite I.finite_toSet).mpr fun k _ => he l k] with n hn
    exact fun l hl k hk => hn l hl k hk
  filter_upwards [hi,hv,B.record p] with n hn hk hp
  rw [← hp]
  exact card_le_card_of_injOn _ (fun l hl => mem_filter.mpr ⟨B.label_mem l n, hk l hl⟩) hn
end Drawing
end Rooted
end OrchardTriple.FiniteRank
end
end SourceFiniteTraceRank
section SourceFiniteTraceTail
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Patches
open Rooted
variable {L a δ : ℝ} (S : Patches L a δ)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def visibleAt (T n : ℕ) (p : S.Sites n) : ℕ :=
  (S.patch n).visible (mesh L a) (mesh L a*T) ((S.patch n).siteIndex p)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def traceCost (L a δ : ℝ) (T : ℕ) :=
  (GraphPatch.countBound L (mesh L a) (mesh L a*T) : ℝ) / δ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include S in
theorem traceCost_nonneg (T : ℕ) : 0 ≤ traceCost L a δ T :=
  div_nonneg (Nat.cast_nonneg _) S.positive.le
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem visible_bound (T n : ℕ) :
    (𝔼 p : S.Sites n, (S.visibleAt T n p : ℝ)) ≤ traceCost L a δ T := by
  let f := fun p : S.Sites n => (S.patch n).siteIndex p
  have hf : Function.Injective f := fun p q he =>
    Subtype.ext ((S.patch n).siteIndex_inj p.2 q.2 he)
  have he := (S.patch n).sum_visible (mesh_pos S) (mesh L a*T) (univ.image f)
  rw [sum_image hf.injOn] at he
  change ∑ p, S.visibleAt T n p ≤ _ at he
  have hn := S.positive
  have hh : (0 : ℝ) < Fintype.card (S.Sites n) := by positivity
  rw [Fintype.expect_eq_sum_div_card,traceCost,div_le_div_iff₀ hh hn,← Nat.cast_sum]
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr he) hn.le)
  rw [Nat.cast_mul,Nat.cast_pow,mul_assoc,mul_comm _ δ]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simpa only [Sites,Fintype.card_coe,GraphPatch.n] using S.dense n
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def traceSites (T j : ℕ) : Mask S.Sites :=
  fun n p => ((dyad j)^2)⁻¹ < (S.visibleAt T n p : ℝ)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def traceCells (T j : ℕ) : Mask S.Cells := S.liftMask (S.traceSites T j)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem trace_bound (T j : ℕ) : ∀ᶠ n in U,
    freq (S.traceCells T j n) ≤ traceCost L a δ T * (dyad j)^2 := by
  filter_upwards with n
  rw [traceCells, S.freq_liftMask]
  apply (mul_le_of_le_one_left (freq_nonneg _) (S.fraction_le n)).trans
  have hp := dyad_pos j
  apply (freq_markov (show 0 < ((dyad j)^2)⁻¹ by positivity)
    (fun p => Nat.cast_nonneg (α := ℝ) (S.visibleAt T n p)) (fun _ hx => hx.le)).trans
  rw [div_inv_eq_mul]
  exact mul_le_mul_of_nonneg_right (S.visible_bound _ _) (sq_nonneg _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def traceTail (r : Root S.Cells) : Prop :=
  ∀ T : ℕ, ∀ᶠ j in atTop, ∃ c : ℝ, |c| ≤ dyad j ∧
    Homogeneous (fun p => gate (observed S.plane r (S.traceCells T j) p)) c
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem typical_trace : Typical S.traceTail :=
  Typical.nat fun T => sparse_means S.plane (S.traceCells T)
    (S.traceCost_nonneg T) (S.trace_bound T)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem trace_small {r : Root S.Cells} (hr : S.traceTail r) (K T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j : ℕ, ∀ᶠ R in U,
      (((box 0 (K*R)).filter (observed S.plane r (S.traceCells T j))).card : ℝ)
        ≤ ε * (R:ℝ)^2 := by
  have hh := dyad_zero.const_mul (8*((K:ℝ)+1)^2)
  rw [mul_zero] at hh
  obtain ⟨j,⟨c,hc,hm⟩,hj⟩ := ((hr T).and ((tendsto_order.mp hh).2 _ hε)).exists
  refine ⟨j,?_⟩
  filter_upwards [(Sweep.rect_upper (fun _ => gate_nonneg _) hm.1 hc (dyad_pos j) K).filter_mono U_le]
    with R hn
  rw [gate_sum] at hn
  exact hn.trans (mul_le_mul_of_nonneg_right hj.le (sq_nonneg _))
end Patches
end OrchardTriple.FiniteRank
end
end SourceFiniteTraceTail
section SourceFiniteCoincidences
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Rooted
variable {L a δ : ℝ} {S : Patches L a δ} {B : Rooted S}
namespace Drawing
variable {D : S.Data} {G : Schedule D.tests} {A : Anchor B G}
    {q : ℕ → Index} {T : ℕ → ℕ} (Y : B.Drawing) (C : Chart A)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem sparse (hr : S.traceTail B.root) : (Y.physical C).SparseCoincidences := by
  intro K ε hε
  obtain ⟨T,ht⟩ := (eventually_typical.mp (Y.typical_fence A K) _ (half_pos hε)).exists
  obtain ⟨j,hj⟩ := S.trace_small hr K T (half_pos hε)
  let M := ⌈((dyad j)^2)⁻¹⌉₊
  let Good := fun q => (0:ℝ) < T ∧ 0 < Y.scale A q T ∧ Y.Fence A q T
  let Many := observed S.plane B.root (S.traceCells T j)
  refine ⟨M,?_⟩
  filter_upwards [ht,hj] with R hn hk
  let W := (box 0 (K*R)).filter (fun q => ¬ Good q) ∪ (box 0 (K*R)).filter Many
  let E : Finset B.Node := W.subtype _
  refine ⟨E,?_,?_⟩
  · have he : E.card ≤ W.card := card_le_card_of_injOn Subtype.val
      (fun p hp => mem_subtype.mp hp) Subtype.val_injective.injOn
    apply le_trans (Nat.cast_le.mpr (he.trans (card_union_le _ _)))
    rw [Nat.cast_add]
    have h₁ : (((box 0 (K*R)).filter (fun q => ¬ Good q)).card : ℝ) < ε/2 * (R:ℝ)^2 := by
      convert! hn using 5
    exact (add_le_add h₁.le hk).trans_eq (by ring)
  · intro p hp hE r I
    have hu : p.val ∉ W := fun hw => hE (mem_subtype.mpr hw)
    have hg : Good p := by_contra fun he => hu (mem_union_left _ (mem_filter.mpr ⟨hp,he⟩))
    have hm : ¬ Many p := fun hm => hu (mem_union_right _ (mem_filter.mpr ⟨hp,hm⟩))
    have hh := Ultrafilter.eventually_not.mpr
      (mt (B.observed_at (S.traceSites T j) p).mpr hm)
    let V := I.filter fun l => B.slope l = B.slope (B.atRole p r) ∧
        Y.offset l = Y.offset (B.atRole p r)
    have hc := hg.2.2.count (p := p) hg.1 hg.2.1 V (by
      intro l hl
      obtain ⟨_,hs,ho⟩ := mem_filter.mp hl
      rw [hs,ho]
      exact Y.incident p r)
    obtain ⟨n,hv,he⟩ := (hc.and hh).exists
    have hle : (S.visibleAt T n (B.site p n) : ℝ) ≤ ((dyad j)^2)⁻¹ := not_lt.mp he
    exact hv.trans (Nat.cast_le (α := ℝ) |>.mp (hle.trans (Nat.le_ceil _)))
end Drawing
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Rich.physical {D : S.Data} {G : Schedule D.tests}
    (h : B.Rich G) (ht : S.traceTail B.root) :
    ∃ P : B.Physical D, P.Geometry ∧ P.SparseCoincidences ∧
      ∀ J K : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ t in typical J, P.Accurate t.2.2 t.1 K ε := by
  obtain ⟨A⟩ := h.anchor
  obtain ⟨Y⟩ := B.drawing A
  obtain ⟨C⟩ := Y.chart A
  exact ⟨Y.physical C,Y.geometry C,Y.sparse C ht,
    fun J K _ hε => Y.typical_accurate C J K hε⟩
end Rooted
end OrchardTriple.FiniteRank
end
end SourceFiniteCoincidences
section SourceCleanFlags
open Finset Filter Topology EuclideanGeometry
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays Average Patches.Data
variable {L a δ : ℝ} {S : Patches L a δ} {D : S.Data} (G : Schedule D.tests)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def flaws (j : ℕ) : Values S.Flags := fun n x => gate (badSites G j n x.1)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem flaws_bound (j : ℕ) : ∀ᶠ n in U, (𝔼 x, flaws G j n x) ≤ 4 * (dyad j)^2 := by
  filter_upwards [G.rare j] with n hn
  apply le_trans _ (mul_le_mul_of_nonneg_left hn (show (0 : ℝ) ≤ 4 by norm_num))
  let f := fun x => gate (badFlags G j n x)
  change _ ≤ 4 * 𝔼 x, f x
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (by norm_num : (3 : ℝ) ≤ 4) (expect_nonneg (fun _ _ => gate_nonneg _)))
  rw [← role_sum f]
  apply expect_le_expect
  intro x _
  have hf (i : Fin 3) (_ : i ∈ univ) : 0 ≤ f (x.1, i) := gate_nonneg _
  change gate (badSites G j n x.1) ≤ _
  by_cases h : badSites G j n x.1
  · rw [gate_of h]
    obtain ⟨i, hi⟩ := h
    exact (gate_of hi).ge.trans (single_le_sum hf (mem_univ i))
  · rw [gate_of_not h]
    exact sum_nonneg hf
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def CleanFlag (π : Perms S.Flags) (r : Root S.Flags) : Prop :=
  ∀ᶠ j in atTop, ∀ k, ∀ᶠ n in U, shift (π n) k (flaws G j n) (r n) ≤ dyad j
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem clean_typical (π : Perms S.Flags) : Typical (CleanFlag G π) := by
  let A (j : ℕ) : Mask S.Flags := fun n x => dyad j < maximal (π n) n (flaws G j n) x
  have hh (j) : ∀ᶠ n in U, freq (A j n) ≤ 4 * dyad j := by
    filter_upwards [flaws_bound G j] with n hn
    apply (freq_maximal (π n) n (dyad_pos j) (fun _ => gate_nonneg _)).trans
    rw [div_le_iff₀ (dyad_pos j),mul_assoc,← sq]
    exact hn
  apply (Typical.tail (A := A) (C := 4) (by norm_num) hh).mono
  intro r hr
  filter_upwards [hr] with j hj
  intro k
  filter_upwards [hj,(eventually_ge_atTop k).filter_mono U_le] with n hn hk
  exact (le_maximal _ hk _ _).trans (le_of_not_gt hn)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Clean (r : Root S.Cells) : Prop :=
  ∀ p : Index, S.active (S.atIndex r p) → ∀ i, let x := S.localFlag i (S.atIndex r p)
    CleanFlag G S.shift x ∧ CleanFlag G (inv S.shift) x
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem chain_typical : Typical (Clean G) :=
  S.typical_each_flag ((clean_typical G S.shift).and (clean_typical G (inv S.shift)))
end OrchardTriple.FiniteRank
end
end SourceCleanFlags
section SourceFiniteGuard
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Arrays
variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
    (T : Plane Ω) {P : Root Ω → Prop}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Shield (T : Plane Ω) (P : Root Ω → Prop) (r : Root Ω) : Prop where
  masks : ∃ A : ℕ → Mask Ω,
    (∀ j s, ¬ observed T s (A j) (0,0) → P s) ∧
    ∀ᶠ j in atTop, ∃ c : ℝ, |c| ≤ dyad j ∧
      Homogeneous (fun p => gate (observed T r (A j) p)) c
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
omit [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)] in
theorem observed_zero (s : Root Ω) (A : Mask Ω) :
    observed T s A (0,0) ↔ ∀ᶠ n in U, A n (s n) := by
  simp only [observed,move,T.translate_zero,Equiv.Perm.one_apply]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Typical.shield (h : Typical P) : Typical (Shield T P) := by
  choose A ha hs using fun j => h _ (sq_pos_of_pos (dyad_pos j))
  have he := sparse_means T A zero_le_one fun j => by simpa only [one_mul] using ha j
  apply he.mono
  intro r hr
  refine ⟨A,?_,hr⟩
  intro j s hn
  rw [observed_zero] at hn
  exact hs j s (Ultrafilter.eventually_not.mpr hn)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def layers (T : Plane Ω) (P : Root Ω → Prop) : ℕ → Root Ω → Prop
  | 0 => P
  | n+1 => Shield T (layers T P n)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Preserved (T : Plane Ω) (P : Root Ω → Prop) (r : Root Ω) : Prop :=
  ∀ n : ℕ, layers T P n r
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Typical.preserved (h : Typical P) : Typical (Preserved T P) := by
  apply Typical.nat
  intro n
  induction n with
  | zero => exact h
  | succ n ih => exact ih.shield T
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
omit [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)] in
theorem Preserved.base {T : Plane Ω} {r : Root Ω} (h : Preserved T P r) : P r := h 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def SparseList (T : Plane Ω) (r : Root Ω) (A : ℕ → ℕ → Mask Ω) : Prop :=
  ∀ k, ∀ᶠ j in atTop, ∃ c : ℝ, |c| ≤ dyad j ∧
    Homogeneous (fun p => gate (observed T r (A k j) p)) c
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
omit [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)] in
theorem Preserved.list {T : Plane Ω} {r : Root Ω} (h : Preserved T P r) :
    ∃ A : ℕ → ℕ → Mask Ω, SparseList T r A ∧
      ∀ s, (∀ k, ∃ j, ¬ observed T s (A k j) (0,0)) → Preserved T P s := by
  choose A ha hs using fun k =>
    (show Shield T (layers T P k) r from h (k+1)).masks
  refine ⟨A,hs,?_⟩
  intro s hu k
  obtain ⟨j,hj⟩ := hu k
  exact ha k j s hj
end Arrays
namespace Rooted
open Patches.Data
variable {L a δ : ℝ} {S : Patches L a δ} {D : S.Data} (G : Schedule D.tests)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Initial (r : Root S.Cells) : Prop :=
  (S.traceTail r ∧ Clean G r) ∧ ∀ h : S.active r, let B : Rooted S := ⟨r,h⟩
    B.chosen D B.center → B.Rich G
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem typical_initial : Typical (Initial G) := by
  have hm := typical_mask S.plane D.markedCells
  have ht := S.typical_everywhere (typical_tail G)
  have hs := sparse_means S.plane (badCells G) (by norm_num : (0 : ℝ) ≤ 4) (Patches.Data.bad_bound G)
  have hr := Typical.all (fun q : QAttributes => Typical.nat (fun k => Typical.nat
    (fun j => typical_mask S.plane (pattern G q k j))))
  have hg := S.typical_each_flag D.typical_good
  apply ((S.typical_trace.and (chain_typical G)).and (hg.and (hm.and (hr.and (ht.and hs))))).mono
  rintro r ⟨hv,hg',hm',hr',ht',hs'⟩
  refine ⟨hv,?_⟩
  intro h B hc
  refine ⟨⟨fun i => hg' i.1.val i.1.2 i.2, hc⟩,hm',hr',?_,hs'⟩
  intro p
  filter_upwards [ht' p] with j hj
  exact Ultrafilter.eventually_not.mp hj
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Admissible (B : Rooted S) : Prop where
  chosen : B.chosen D B.center
  preserved : Preserved S.plane (Initial G) B.root
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem admissible_exists : ∃ B : Rooted S, Admissible G B := by
  obtain ⟨B,h,p⟩ := generic_exists D ((typical_initial G).preserved S.plane)
  exact ⟨B,h.origin,p⟩
namespace Admissible
variable {G} {B : Rooted S} (h : Admissible G B)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include h in
theorem rich : B.Rich G := h.preserved.base.2 B.occupied h.chosen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include h in
theorem trace : S.traceTail B.root := h.preserved.base.1.1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include h in
theorem clean : Clean G B.root := h.preserved.base.1.2
end Admissible
end Rooted
end OrchardTriple.FiniteRank
end
end SourceFiniteGuard
section SourceFiniteWindow
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def reach (p : Index) : ℕ := p.1.natAbs + p.2.natAbs
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem reach_mem (p q : Index) : p + q ∈ box p (reach q) := by
  rw [mem_box,reach]
  simp only [Prod.fst_add,Prod.snd_add,Nat.cast_add]
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem box_shift (p : Index) {q : Index} {k : ℕ} (h : q ∈ box (0,0) k) :
    p + q ∈ box p k := by
  rw [mem_box] at h ⊢
  simp only [Prod.fst_add,Prod.snd_add]
  omega
namespace Window
variable (J : ℕ)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def width (n : ℕ) := (J+1)*n
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Cells (n : ℕ) := Torus (width J n)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def plane : Plane (Cells J) := torusPlane (width J)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def embed (n : ℕ) := tile (width J n)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def decode (n : ℕ) (x : Cells J n) : Index :=
  Classical.epsilon (fun q => q ∈ box (0,0) (width J n) ∧ embed J n q = x)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem inner (n : ℕ) : box (0,0) (J*n) ⊆ box (0,0) (width J n) :=
  box_mono (Nat.mul_le_mul_right _ (Nat.le_succ J))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem decode_embed {n : ℕ} {p : Index} (h : p ∈ box (0,0) (width J n)) :
    decode J n (embed J n p) = p := by
  have hh : decode J n (embed J n p) ∈ box (0,0) (width J n) ∧
      embed J n (decode J n (embed J n p)) = embed J n p :=
    Classical.epsilon_spec (p := fun q =>
      q ∈ box (0,0) (width J n) ∧ embed J n q = embed J n p) ⟨p,h,rfl⟩
  exact tile_inj _ hh.1 h hh.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def centers (r : Root (Cells J)) (n : ℕ) := decode J n (r n)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Interior (r : Root (Cells J)) : Prop :=
  ∀ᶠ n in U, centers J r n ∈ box (0,0) (J*n) ∧ embed J n (centers J r n) = r n
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem shift {r : Root (Cells J)} (h : Interior J r) (x : Index) :
    ∀ᶠ n in U, decode J n ((plane J).translate x n (r n)) = centers J r n + x := by
  filter_upwards [h, (eventually_ge_atTop (reach x)).filter_mono U_le] with n hn hk
  have he : (plane J).translate x n (r n) = embed J n (centers J r n + x) := by
    rw [plane,torus_translate,← hn.2,embed,tile_add]
  rw [he]
  apply decode_embed
  apply box_mono _ (mem_box_add (reach_mem _ x) hn.1)
  unfold width
  rw [add_mul,one_mul]
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def event (E : ℕ → Finset Index) : Mask (Cells J) :=
  fun n x => x ∈ (E n).image (embed J n)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem event_freq (E : ℕ → Finset Index) (n : ℕ) :
    freq (event J E n) = (((E n).image (embed J n)).card : ℝ) / (2*(width J n : ℝ)+1)^2 := by
  rw [freq,Fintype.expect_eq_sum_div_card,gate_sum]
  have he : univ.filter (event J E n) = (E n).image (embed J n) := by
    ext x
    simp [event]
  rw [he,card_torus]
  push_cast
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Populous (E : ℕ → Finset Index) : Prop where
  inside : ∀ᶠ n in U, E n ⊆ box (0,0) (J*n)
  dense : ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in U, η*(n:ℝ)^2 ≤ (E n).card
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem negligible {E : ℕ → Finset Index} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ᶠ n in U, ((E n).card:ℝ) ≤ ε*(n:ℝ)^2) :
    ∀ᶠ n in U, freq (event J E n) ≤ ε := by
  filter_upwards [h] with n hn
  rw [event_freq,div_le_iff₀ (by positivity)]
  apply le_trans (Nat.cast_le.mpr card_image_le) (hn.trans _)
  apply mul_le_mul_of_nonneg_left _ hε.le
  apply pow_le_pow_left₀ (by positivity)
  have he : (n:ℝ) ≤ width J n := by exact_mod_cast Nat.le_mul_of_pos_left n (Nat.succ_pos J)
  linarith
variable {J} {E : ℕ → Finset Index}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Populous.mass (h : Populous J E) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in U, η ≤ freq (event J E n) := by
  obtain ⟨η,hη,hh⟩ := h.dense
  refine ⟨η/(2*((J:ℝ)+1)+1)^2,by positivity,?_⟩
  filter_upwards [hh,h.inside,(eventually_ge_atTop 1).filter_mono U_le] with n hn hi ht
  have hinj : Set.InjOn (embed J n) ↑(E n) :=
    (tile_inj _).mono (show ↑(E n) ⊆ ↑(box (0,0) (width J n)) from hi.trans (inner J n))
  rw [event_freq,card_image_of_injOn hinj,div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_right hn (sq_nonneg _))
  rw [mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hη.le
  apply pow_le_pow_left₀ (by positivity)
  have he : (1:ℝ) ≤ n := by exact_mod_cast ht
  unfold width
  push_cast
  linarith
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Populous.select (h : Populous J E) {P : Root (Cells J) → Prop} (hp : Typical P) :
    ∃ r : Root (Cells J), P r ∧ Interior J r ∧ ∀ᶠ n in U, centers J r n ∈ E n := by
  obtain ⟨η,hη,hf⟩ := h.mass
  obtain ⟨r,hr,he⟩ := hp.exists _ hη hf
  have hh : ∀ᶠ n in U, centers J r n ∈ E n ∧ embed J n (centers J r n) = r n := by
    filter_upwards [he,h.inside] with n hn hi
    obtain ⟨p,hp,hq⟩ := mem_image.mp hn
    unfold centers
    rw [← hq,decode_embed _ (inner _ _ (hi hp))]
    exact ⟨hp,rfl⟩
  exact ⟨r,hr,(hh.and h.inside).mono fun _ hn => ⟨hn.2 hn.1.1,hn.1.2⟩,
    hh.mono fun _ hn => hn.1⟩
end Window
end OrchardTriple.FiniteRank
end
end SourceFiniteWindow
section SourceFiniteSeen
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Window
variable (J : ℕ)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem exclude {P : ℕ → Index → Prop} (ε : ℝ) (hε : 0 < ε)
    (h : ∀ᶠ n in U, (((box 0 (J*n)).filter (P n)).card : ℝ) ≤ ε*(n:ℝ)^2) :
    ∃ B : Mask (Cells J), (∀ᶠ n in U, freq (B n) ≤ ε) ∧
      ∀ r : Root (Cells J), Interior J r → (∀ᶠ n in U, ¬ B n (r n)) →
        ∀ᶠ n in U, ¬ P n (centers J r n) := by
  let E := fun n => (box 0 (J*n)).filter (P n)
  refine ⟨event J E,negligible J hε h,?_⟩
  intro r hi hr
  filter_upwards [hr,hi] with n hn ht
  exact fun hp => hn (mem_image.mpr ⟨_,mem_filter.mpr ⟨ht.1,hp⟩,ht.2⟩)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem sparse {Ω : ℕ → Type*} {T : Plane Ω} {r : Root Ω} {A : ℕ → ℕ → Mask Ω}
    (h : SparseList T r A) :
    Typical (fun s : Root (Cells J) => Interior J s →
      ∀ k, ∃ j, ∀ᶠ n in U, ¬ observed T r (A k j) (centers J s n)) := by
  suffices Typical (fun s : Root (Cells J) =>
      ∀ k, Interior J s → ∃ j, ∀ᶠ n in U, ¬ observed T r (A k j) (centers J s n)) by
    exact this.mono fun _ hs hi k => hs k hi
  apply Typical.nat
  intro k ε hε
  have hh := dyad_zero.const_mul (8*((J:ℝ)+1)^2)
  rw [mul_zero] at hh
  obtain ⟨j,⟨c,hc,hm⟩,hj⟩ := ((h k).and ((tendsto_order.mp hh).2 _ hε)).exists
  have he : ∀ᶠ n in U, (((box 0 (J*n)).filter (observed T r (A k j))).card : ℝ) ≤
      ε*(n:ℝ)^2 := by
    filter_upwards [(Sweep.rect_upper (fun _ => gate_nonneg _) hm.1 hc (dyad_pos j) J).filter_mono U_le]
      with n hn
    rw [gate_sum] at hn
    exact hn.trans (mul_le_mul_of_nonneg_right hj.le (sq_nonneg _))
  obtain ⟨B,hB,hb⟩ := exclude J (P := fun _ => observed T r (A k j)) ε hε he
  exact ⟨B,hB,fun s hs hi => ⟨j,hb s hi hs⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Miss (f : Index → ℝ) (k : ℕ) (p : Index) := ∀ x ∈ box 0 k, ¬ 0 < f (p+x)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Miss.shift {f : Index → ℝ} {k : ℕ} {p : Index} (h : Miss f k p) :
    rectShift f k p ≤ 0 := by
  unfold rectShift rectangle
  rw [expect_eq_sum_div_card]
  apply div_nonpos_of_nonpos_of_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonpos
  intro b hb
  rw [expect_eq_sum_div_card]
  apply div_nonpos_of_nonpos_of_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonpos
  intro a ha
  change f (((a:ℤ),(b:ℤ)) + p) ≤ 0
  rw [add_comm]
  exact not_lt.mp (h _ (corner_subset k (mem_corner.mpr (by
    simp only [mem_range] at ha hb
    omega))))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem few_miss {f : Index → ℝ} {c : ℝ} (h : Homogeneous f c) (hc : 0 < c)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ᶠ n in U, (((box 0 (J*n)).filter (Miss f k)).card : ℝ) ≤ ε*(n:ℝ)^2 := by
  let t := ε*c / (8*((J:ℝ)+1)^2)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨k,_,d,hd,hm⟩ := h.2 _ ht
  refine ⟨k,?_⟩
  filter_upwards [(Sweep.rect_upper (fun _ => abs_nonneg _) hm hd.le ht J).filter_mono U_le]
    with n hn
  have he : 8*((J:ℝ)+1)^2*t = ε*c := mul_div_cancel₀ _ (by positivity)
  rw [he,mul_right_comm] at hn
  rw [← gate_sum,← mul_le_mul_iff_left₀ hc, sum_mul]
  apply le_trans _ hn
  apply sum_le_sum
  intro p _
  by_cases hp : Miss f k p
  · rw [gate_of hp,one_mul]
    exact (by linarith only [hp.shift] : c ≤ -(rectShift f k p - c)).trans (neg_le_abs _)
  · rw [gate_of_not hp,zero_mul]
    exact abs_nonneg _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem seen {f : Index → ℝ} {c : ℝ} (h : Homogeneous f c) (hc : 0 < c) :
    Typical (fun s : Root (Cells J) => Interior J s →
      ∃ x : Index, ∀ᶠ n in U, 0 < f (centers J s n + x)) := by
  intro ε hε
  obtain ⟨k,hk⟩ := few_miss J h hc hε
  obtain ⟨B,hB,hb⟩ := exclude J (P := fun _ => Miss f k) ε hε hk
  refine ⟨B,hB,?_⟩
  intro s hs hi
  let E := fun n x => x ∈ box 0 k ∧ 0 < f (centers J s n+x)
  let p := fun n => Classical.epsilon (E n)
  have he : ∀ᶠ n in U, E n (p n) := by
    filter_upwards [hb s hi hs] with n hn
    unfold Miss at hn
    push Not at hn
    exact Classical.epsilon_spec (p := E n) hn
  obtain ⟨x,hx⟩ := stabilize p (he.mono fun _ hn => hn.1)
  exact ⟨x,(he.and hx).mono fun _ hn => hn.2 ▸ hn.1.2⟩
end Window
end OrchardTriple.FiniteRank
end
end SourceFiniteSeen
section SourceFiniteObserve
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Arrays
variable {Ω : ℕ → Type*} [∀ n, Nonempty (Ω n)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem realize {ι : Type*} [Countable ι] [Nonempty ι]
    (P : ι → ∀ n, Ω n → Prop)
    (h : ∀ F : Finset ι, ∀ᶠ n in U, ∃ x : Ω n, ∀ i ∈ F, P i n x) :
    ∃ r : Root Ω, ∀ i, ∀ᶠ n in U, P i n (r n) := by
  obtain ⟨f,hf⟩ := exists_surjective_nat ι
  let V := fun j => (range (j+1)).image f
  obtain ⟨k,hk,hv⟩ := slow _ (fun j => h (V j))
  let r := fun n => Classical.epsilon (fun x => ∀ i ∈ V (k n), P i n x)
  refine ⟨r,?_⟩
  intro i
  obtain ⟨j,rfl⟩ := hf i
  filter_upwards [hv,hk.eventually (eventually_ge_atTop j)] with n hn ht
  exact Classical.epsilon_spec (hn (k n) le_rfl) _ (mem_image.mpr
    ⟨j,mem_range.mpr (Nat.lt_succ_of_le ht),rfl⟩)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem eventual_truth (P : ℕ → Prop) :
    ∀ᶠ n in U, P n ↔ ∀ᶠ m in U, P m := by
  by_cases h : ∀ᶠ n in U, P n
  · exact h.mono fun _ hn => iff_of_true hn h
  · exact (Ultrafilter.eventually_not.mpr h).mono fun _ hn => iff_of_false hn h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem transfer_tests {ι : Type*} [Countable ι] [Nonempty ι]
    (T : Plane Ω) (r : Root Ω) (A : ι → Mask Ω) (q : ℕ → Index) :
    ∃ s : Root Ω, ∀ i x, observed T s (A i) x ↔ ∀ᶠ n in U, observed T r (A i) (q n + x) := by
  let L := fun i x => ∀ᶠ n in U, observed T r (A i) (q n + x)
  let P := fun (i : ι × Index) n (s : Ω n) => A i.1 n (T.translate i.2 n s) ↔ L i.1 i.2
  have hh (F : Finset (ι × Index)) : ∀ᶠ n in U, ∃ s, ∀ i ∈ F, P i n s := by
    obtain ⟨m,hm⟩ := ((eventually_all_finite F.finite_toSet).mpr
      fun i _ => eventual_truth (fun m => observed T r (A i.1) (q m + i.2))).exists
    have hu (i : ι × Index) (hi : i ∈ F) :
        ∀ᶠ n in U, P i n (T.translate (q m) n (r n)) := by
      filter_upwards [eventual_truth
        (fun n => A i.1 n (move (T.translate (q m + i.2)) r n))] with n hn
      unfold P
      apply Iff.trans _ (hm i hi)
      rw [move,add_comm (q m),T.translate_add,Equiv.Perm.mul_apply] at hn
      rw [add_comm (q m)]
      exact hn
    exact ((eventually_all_finite F.finite_toSet).mpr hu).mono fun _ hn => ⟨_,hn⟩
  obtain ⟨s,hs⟩ := realize P hh
  refine ⟨s,?_⟩
  intro i x
  constructor
  · intro hn
    obtain ⟨n,h₁,h₂⟩ := ((hs (i,x)).and hn).exists
    exact h₁.mp h₂
  · intro hn
    exact (hs (i,x)).mono fun _ h' => h'.mpr hn
end Arrays
namespace Patches.Data
variable {L a δ : ℝ} {S : Patches L a δ} (D : S.Data)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def alive (i : Fin 3) : Mask S.Cells :=
  fun n x => D.keep.mask n (S.read n x,i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def sameShift (S : Patches L a δ) (d : Index) (i : Fin 3) : Mask S.Cells :=
  fun n x => label (F := S.fam n) (S.read n x,i) =
    label (F := S.fam n) (S.read n (S.plane.translate d n x),i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def less (i : Fin 3) (c : Fin 3) (a : ℚ) : Mask S.Cells :=
  fun n x => D.attrs n (S.read n x) i c < (a:ℝ)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Code := Bool ⊕ Fin 3 ⊕ (Index × Fin 3) ⊕ (Fin 3 × Fin 3 × ℚ) ⊕ (ℕ × ℕ)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def probe (A : ℕ → ℕ → Mask S.Cells) : Code → Mask S.Cells
  | .inl false => S.occupied
  | .inl true => D.markedCells
  | .inr (.inl r) => D.alive r
  | .inr (.inr (.inl (d,r))) => sameShift S d r
  | .inr (.inr (.inr (.inl (r,c,t)))) => D.less r c t
  | .inr (.inr (.inr (.inr (k,j)))) => A k j
end Patches.Data
end OrchardTriple.FiniteRank
end
end SourceFiniteObserve
section SourceFiniteTransport
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Rooted
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {q : ℕ → Index}
open Patches.Data
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def linked (B : Rooted S) (B' : Rooted S) (q : ℕ → Index) (M : Mask S.Cells) : Prop :=
  ∀ x : Index, observed S.plane B'.root M x ↔ ∀ᶠ n in U, observed S.plane B.root M (q n + x)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Transport (B B' : Rooted S) (G : Schedule D.tests) (q : ℕ → Index) : Prop where
  source : Admissible G B
  target : Admissible G B'
  active : linked B B' q S.occupied
  marked : linked B B' q D.markedCells
  live : ∀ i, linked B B' q (D.alive i)
  same : ∀ d i, linked B B' q (sameShift S d i)
  less : ∀ i c t, linked B B' q (D.less i c t)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Admissible.transport (h : Admissible G B) (J : ℕ) :
    Typical (fun r : Root (Window.Cells J) => Window.Interior J r →
      (∀ᶠ n in U, observed S.plane B.root D.markedCells (Window.centers J r n)) →
        ∃ B' : Rooted S, Transport B B' G (Window.centers J r)) := by
  obtain ⟨A,hA,hp⟩ := h.preserved.list
  apply (Window.sparse J hA).mono
  intro r hr hi hm
  let q := Window.centers J r
  obtain ⟨s,hs⟩ := transfer_tests S.plane B.root (D.probe A) q
  have he : observed S.plane s D.markedCells (0,0) := by
    apply (hs (.inl true) (0,0)).mpr
    filter_upwards [hm] with n hn
    rw [show (0,0) = (0:Index) from rfl,add_zero]
    exact hn
  have ho : S.active s := by
    rw [observed_zero] at he
    exact he.mono fun _ hn => hn.1
  let B' : Rooted S := ⟨s,ho⟩
  have hu : B'.chosen D B'.center := (B'.observed_at D.chosen B'.center).mp he
  have had : Admissible G B' := by
    refine ⟨hu,hp s ?_⟩
    intro k
    obtain ⟨j,hj⟩ := hr hi k
    refine ⟨j,?_⟩
    intro he
    have hh := (hs (.inr (.inr (.inr (.inr (k,j))))) (0,0)).mp he
    obtain ⟨n,h₁,h₂⟩ := (hh.and hj).exists
    rw [show (0,0) = (0 : Index) from rfl,add_zero] at h₁
    exact h₂ h₁
  exact ⟨B',h,had,hs (.inl false),hs (.inl true),fun i => hs (.inr (.inl i)),
    fun d i => hs (.inr (.inr (.inl (d,i)))),
    fun i c t => hs (.inr (.inr (.inr (.inl (i,c,t)))))⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def copyNode (B : Rooted S) (q : ℕ → Index) (x : Index) (n : ℕ) : B.Node :=
  if h : S.active (S.atIndex B.root (q n + x)) then ⟨q n + x,h⟩ else B.center
namespace Transport
variable (H : Transport B B' G q)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include H in
theorem copy (p : B'.Node) :
    ∀ᶠ n in U, (B.copyNode q p n).val = q n + p := by
  have hh : ∀ᶠ n in U, S.active (S.atIndex B.root (q n + p)) := (H.active p).mp p.2
  filter_upwards [hh] with n hn
  rw [copyNode,dif_pos hn]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include H in
theorem inactive {x : Index} (h : ¬ S.active (S.atIndex B'.root x)) :
    ∀ᶠ n in U, ¬ S.active (S.atIndex B.root (q n + x)) :=
  Ultrafilter.eventually_not.mpr (mt (H.active x).mpr h)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include H in
theorem mask (p : B'.Node) {M : Mask S.Cells} (h : linked B B' q M) :
    observed S.plane B'.root M p ↔
      ∀ᶠ n in U, observed S.plane B.root M (B.copyNode q p n) := by
  rw [h p]
  exact eventually_congr ((H.copy p).mono fun _ hn => by rw [hn])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include H in
theorem copy_chosen (p : B'.Node) :
    B'.chosen D p ↔ ∀ᶠ n in U, B.chosen D (B.copyNode q p n) := by
  rw [chosen,← B'.observed_at D.chosen p]
  exact (H.mask p H.marked).trans
    (eventually_congr (.of_forall fun _ => B.observed_at D.chosen _))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include H in
theorem copy_live (p : B'.Node) (i : Fin 3) :
    B'.live D (B'.atRole p i) ↔
      ∀ᶠ n in U, B.live D (B.atRole (B.copyNode q p n) i) := by
  rw [atRole,H.target.rich.good.live_iff]
  exact (H.mask p (H.live i)).trans
    (eventually_congr (.of_forall fun n => (H.source.rich.good.live_iff (B.copyNode q p n,i)).symm))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem shared {C : Rooted S} (p z : C.Node) (i : Fin 3) {d : Index}
    (hd : d + p.val = z.val) :
    observed S.plane C.root (sameShift S d i) p ↔ C.atRole p i = C.atRole z i := by
  rw [atRole,atRole,← C.same_iff]
  have he (n) : S.plane.translate d n (S.atIndex C.root p n) = S.atIndex C.root z n := by
    unfold Patches.atIndex
    rw [← hd,move,move,S.plane.translate_add,Equiv.Perm.mul_apply]
  apply eventually_congr
  exact .of_forall fun n => by
    change label (F := S.fam n) (S.read n (S.atIndex C.root p n),i) =
      label (F := S.fam n) (S.read n (S.plane.translate d n (S.atIndex C.root p n)),i) ↔ _
    rw [he]
    rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include H in
theorem copy_same (p z : B'.Node) (i : Fin 3) :
    B'.atRole p i = B'.atRole z i ↔
      ∀ᶠ n in U, B.atRole (B.copyNode q p n) i = B.atRole (B.copyNode q z n) i := by
  let d := z.val - p.val
  have hd : d + p.val = z.val := sub_add_cancel _ _
  rw [← shared p z i hd,H.mask p (H.same d i)]
  apply eventually_congr
  filter_upwards [H.copy p,H.copy z] with n hn hk
  apply shared
  rw [hn,hk,add_left_comm,hd]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include H in
theorem copy_carrier {p z : B'.Node} {i j : Fin 3} (h : B'.atRole p i = B'.atRole z j) :
    ∀ᶠ n in U, B.atRole (B.copyNode q p n) i = B.atRole (B.copyNode q z n) j := by
  have he : i = j := B'.same_role (i := (p,i)) (j := (z,j)) h
  subst j
  exact (H.copy_same p z i).mp h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem less_le {C : Rooted S} (h : C.Good D)
    {p : C.Node} {i : Fin 3} {c : Fin 3} {t : ℚ}
    (ht : observed S.plane C.root (D.less i c t) p) : C.attr D p i c ≤ t :=
  le_of_tendsto (h.attr_limit p i c) (ht.mono fun _ hn => le_of_lt hn)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem ge_less {C : Rooted S} (h : C.Good D)
    {p : C.Node} {i : Fin 3} {c : Fin 3} {t : ℚ}
    (ht : ¬ observed S.plane C.root (D.less i c t) p) : (t:ℝ) ≤ C.attr D p i c :=
  ge_of_tendsto (h.attr_limit p i c)
    ((Ultrafilter.eventually_not.mpr ht).mono fun _ hn => not_lt.mp hn)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include H in
theorem copy_attr (p : B'.Node) (i : Fin 3) (c : Fin 3) :
    Tendsto (fun n => B.attr D (B.copyNode q p n) i c) U (𝓝 (B'.attr D p i c)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨t,ht,ht'⟩ := exists_rat_btwn ha
    have hh := mt (less_le H.target.rich.good (p := p) (i := i) (c := c) (t := t)) ht'.not_ge
    rw [H.mask p (H.less i c t)] at hh
    filter_upwards [Ultrafilter.eventually_not.mpr hh] with n hn
    exact ht.trans_le (ge_less H.source.rich.good hn)
  · intro a ha
    obtain ⟨t,ht,ht'⟩ := exists_rat_btwn ha
    have hh : observed S.plane B'.root (D.less i c t) p :=
      by_contra fun hn => ht.not_ge (ge_less H.target.rich.good hn)
    rw [H.mask p (H.less i c t)] at hh
    filter_upwards [hh] with n hn
    exact lt_of_le_of_lt (less_le H.source.rich.good hn) ht'
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include H in
theorem copy_slope (p : B'.Node) (i : Fin 3) :
    Tendsto (fun n => B.slope (B.atRole (B.copyNode q p n) i)) U
      (𝓝 (B'.slope (B'.atRole p i))) := H.copy_attr p i 0
end Transport
end Rooted
end OrchardTriple.FiniteRank
end
end SourceFiniteTransport
section SourceFiniteUniform
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Arrays
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem abs_sum_bound (a b : ℝ) : |a| ≤ |b| + |a-b| := by
  simpa only [sub_zero,add_comm] using abs_sub_le a b 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def UniformError (f g : Index → ℝ) (ε : ℝ) := ∀ p : Index, |f p - g p| ≤ ε

end Arrays
end OrchardTriple.FiniteRank
end
end SourceFiniteUniform
end
end
