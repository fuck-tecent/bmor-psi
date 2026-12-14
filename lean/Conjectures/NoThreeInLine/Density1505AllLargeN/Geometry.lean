import Conjectures.NoThreeInLine.Density1505AllLargeN.Foundations

/- Adapted and reorganized from cptdavijones, DensityGain, Apache 2.0,
Goldbach proofs revision 3f9c8ada1527e3ae6819831fde38412dd94bef5d.
Thomas Prellberg, arXiv 2612.12629v1. This variant uses a sharper angular
certificate, a different scale, adjusted point bounds and new extraction. -/

/- RayStripGeometry -/
namespace Radial1505
/-! Positive reflected rays of the field in Prellberg, arXiv:2612.12629v1,
§4–5. Parameters and lengths in this module are in unit-square coordinates. -/

open MeasureTheory Set Finset
open NoThreeInLineWavefront

namespace Wavefront.RayGeometry

def reflCoord (b : Bool) (x : ℝ) : ℝ := if b then 1-x else x
def corner (b : Bool) : ℝ := if b then 0 else 1
def slope (b : Bool) (m : ℝ) : ℝ := if b then -m else m

/-- Bounds of the preimage of an original cell after reflecting a coordinate. -/
noncomputable def lower (b : Bool) (i : Fin 6) : ℝ :=
  if b then 1-((i:ℝ)+1)/6 else (i:ℝ)/6
noncomputable def upper (b : Bool) (i : Fin 6) : ℝ :=
  if b then 1-(i:ℝ)/6 else ((i:ℝ)+1)/6

private theorem reflect_cell (b : Bool) (i : Fin 6) {z : ℝ}
    (hl : z ≠ lower b i) (hh : z ≠ upper b i) :
    ((i:ℝ)/6 ≤ reflCoord b z ∧ reflCoord b z < ((i:ℝ)+1)/6) ↔
      lower b i < z ∧ z ≤ upper b i := by
  cases b <;> simp [reflCoord, lower, upper] at * <;> grind

private theorem affine_refl (s : Bool) (y t m : ℝ) :
    reflCoord s y + t*slope s m = reflCoord s (y+t*m) := by
  cases s <;> simp [reflCoord,slope]; ring

private theorem distance_refl (r s : Bool) (x y : ℝ) :
    (1-reflCoord r x)^2+(1-reflCoord s y)^2 =
    (x-corner r)^2+(y-corner s)^2 := by
  cases r <;> cases s <;> simp [reflCoord,corner] <;> ring

noncomputable def rootRadius (r s : Bool) (x y : ℝ) : ℝ :=
  (1-reflCoord r x)^2 + (1-reflCoord s y)^2

/-- The actual swept six-by-six field along a positive ray in reflected coordinates. -/
noncomputable def rayValue (r s : Bool) (x y m t : ℝ) : ℝ :=
  Slices.field (reflCoord r (x+t)) (reflCoord s y) t (rootRadius r s x y) (slope s m)

noncomputable def beginTime (r s : Bool) (x y m : ℝ) (i j : Fin 6) : ℝ :=
  max 0 (max (Ray.entry x y (corner r) (corner s) m)
    (max (lower r i - x) ((lower s j-y)/m)))

noncomputable def endTime (r s : Bool) (x y m : ℝ) (i j : Fin 6) : ℝ :=
  min 1 (min (upper r i - x) ((upper s j-y)/m))

noncomputable def cellContribution (r s : Bool) (x y m t : ℝ) (i j : Fin 6) : ℝ :=
  (if (i:ℝ)/6 ≤ reflCoord r (x+t) ∧ reflCoord r (x+t) < ((i:ℝ)+1)/6
    then (pattern i j:ℝ)/10 else 0) *
  Slices.indicator (Slices.occupied (reflCoord r (x+t)) (reflCoord s y) t
    ((j:ℝ)/6) (((j:ℝ)+1)/6) (rootRadius r s x y)) (slope s m)

private theorem cell_ae (r s : Bool) (x y : ℝ) {m : ℝ} (hm : 0 < m) (i j : Fin 6) :
    ∀ᵐ t : ℝ, t ∈ Ioc (0:ℝ) 1 → cellContribution r s x y m t i j =
      (Ioc (beginTime r s x y m i j) (endTime r s x y m i j)).indicator
        (fun _ => (pattern i j:ℝ)/10) t := by
  filter_upwards [volume.ae_ne (lower r i-x), volume.ae_ne (upper r i-x),
    volume.ae_ne ((lower s j-y)/m), volume.ae_ne ((upper s j-y)/m),
    volume.ae_ne (Ray.entry x y (corner r) (corner s) m)] with t hxl hxu hyl hyu hent
  rintro ⟨ht, ht'⟩
  have hx := reflect_cell r i (z := x+t) (by intro h; apply hxl; linarith)
    (by intro h; apply hxu; linarith)
  have hy := reflect_cell s j (z := y+t*m)
    (by intro h; apply hyl; apply (eq_div_iff hm.ne').mpr; linarith)
    (by intro h; apply hyu; apply (eq_div_iff hm.ne').mpr; linarith)
  have hcircle : rootRadius r s x y ≤
      (1-reflCoord r (x+t))^2 + (1-(reflCoord s y + t*slope s m))^2 ↔
      Ray.entry x y (corner r) (corner s) m < t := by
    rw [rootRadius, affine_refl, distance_refl, distance_refl]
    rw [show t*m = m*t by ring, Ray.outside_iff _ _ _ _ _ _ ht]
    exact le_iff_lt_or_eq.trans (or_iff_left hent.symm)
  let X := (i:ℝ)/6 ≤ reflCoord r (x+t) ∧ reflCoord r (x+t) < ((i:ℝ)+1)/6
  let Y := slope s m ∈ Slices.occupied (reflCoord r (x+t)) (reflCoord s y) t
    ((j:ℝ)/6) (((j:ℝ)+1)/6) (rootRadius r s x y)
  have hyy : Y ↔ (lower s j < y+t*m ∧ y+t*m ≤ upper s j) ∧
      Ray.entry x y (corner r) (corner s) m < t := by
    change (_ ≤ _ ∧ _ < _ ∧ _ ≤ _) ↔ _
    rw [← and_assoc, hcircle, affine_refl, hy]
  have heq : X ∧ Y ↔ t ∈ Ioc (beginTime r s x y m i j) (endTime r s x y m i j) := by
    rw [hyy]
    change ((_ ∧ _) ∧ _) ↔ _
    rw [hx]
    simp only [Set.mem_Ioc, beginTime, endTime, max_lt_iff, le_min_iff,
      div_lt_iff₀ hm, le_div_iff₀ hm]
    constructor <;> rintro h <;> grind
  change (if X then (pattern i j : ℝ)/10 else 0) *
    Slices.indicator _ _ = _
  by_cases hX : X
  · by_cases hY : Y
    · have hI := heq.mp ⟨hX,hY⟩
      simp only [hX, ite_true, Slices.indicator, Set.indicator_of_mem hY,
        Set.indicator_of_mem hI, mul_one]
    · have hI : t ∉ Ioc (beginTime r s x y m i j) (endTime r s x y m i j) :=
        fun h => hY (heq.mpr h).2
      simp only [hX, ite_true, Slices.indicator, Set.indicator_of_notMem hY,
        Set.indicator_of_notMem hI, mul_zero]
  · have hI : t ∉ Ioc (beginTime r s x y m i j) (endTime r s x y m i j) :=
      fun h => hX (heq.mpr h).1
    simp [hX, hI]

/-- Exact positive-ray integral, with the half-open cell conventions, exit
from the root circle and both coordinate reflections accounted for. -/
theorem ray_integral_cells (r s : Bool) (x y : ℝ) {m : ℝ} (hm : 0 < m) :
    (∫ t in (0:ℝ)..1, rayValue r s x y m t) =
      ∑ i : Fin 6, ∑ j : Fin 6, max (endTime r s x y m i j - beginTime r s x y m i j) 0 *
        ((pattern i j : ℝ)/10) := by
  let I (i j : Fin 6) := Ioc (beginTime r s x y m i j) (endTime r s x y m i j)
  let g (i j : Fin 6) := (I i j).indicator (fun _ => (pattern i j:ℝ)/10)
  have hsubset (i j : Fin 6) : I i j ⊆ Ioc (0:ℝ) 1 := fun _ h =>
    ⟨lt_of_le_of_lt (le_max_left _ _) h.1, le_trans h.2 (min_le_left _ _)⟩
  have hi (i j : Fin 6) : Integrable (g i j) (volume.restrict (Ioc 0 1)) :=
    (integrable_const _).indicator measurableSet_Ioc
  have ae : ∀ᵐ t : ℝ, ∀ i j : Fin 6, t ∈ Ioc (0:ℝ) 1 →
      cellContribution r s x y m t i j = g i j t :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => cell_ae r s x y hm i j
  calc
    _ = ∫ t in (0:ℝ)..1, ∑ i : Fin 6, ∑ j : Fin 6, g i j t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [ae] with t he
      rw [uIoc_of_le zero_le_one]
      intro ht
      change (∑ i : Fin 6, ∑ j : Fin 6, cellContribution r s x y m t i j) = _
      simp only [he _ _ ht]
    _ = _ := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro i _
        rw [integral_finsetSum _ (fun j _ => hi i j)]
        apply Finset.sum_congr rfl
        intro j _
        rw [show g i j = (I i j).indicator (fun _ => (pattern i j:ℝ)/10) from rfl,
          integral_indicator_const _ measurableSet_Ioc, measureReal_restrict_apply measurableSet_Ioc,
          inter_eq_left.mpr (hsubset i j), Real.volume_real_Ioc, smul_eq_mul]
      · intro i _
        exact integrable_finsetSum _ (fun j _ => hi i j)

end Wavefront.RayGeometry
end Radial1505

/- ProfileCap -/
namespace Radial1505
/-! Profile bounds for the six-by-six density of Prellberg, Sections 4 and 5,
arXiv 2612.12629v1. Both coordinates are in units of the grid side. -/
namespace Wavefront.ProfileCap
open NoThreeInLineWavefront Wavefront.Slices Wavefront.Angular MeasureTheory Set

def band (i : Fin 6) (x : ℝ) : Prop :=
  (i : ℝ)/6 ≤ x ∧ x < ((i : ℝ)+1)/6

noncomputable instance (i : Fin 6) (x : ℝ) : Decidable (band i x) := by unfold band; infer_instance

private theorem band_unique {i j : Fin 6} {x : ℝ} (hi : band i x) (hj : band j x) :
    i = j := by
  have h₁ : (i:ℝ) < (j:ℝ)+1 := by linarith [hi.1,hj.2]
  have h₂ : (j:ℝ) < (i:ℝ)+1 := by linarith [hj.1,hi.2]
  have h₁' : i.val < j.val+1 := by exact_mod_cast h₁
  have h₂' : j.val < i.val+1 := by exact_mod_cast h₂
  exact Fin.ext (by omega)

private theorem band_board {i : Fin 6} {x : ℝ} (hx : band i x) : 0 ≤ x ∧ x ≤ 1 := by
  have hi : (i:ℝ) ≤ 5 := by exact_mod_cast (show i.val ≤ 5 by omega)
  have hi' : (0:ℝ) ≤ i.val := by positivity
  constructor <;> linarith [hx.1,hx.2]

noncomputable def density (x y : ℝ) : ℝ :=
  ∑ i : Fin 6, ∑ j : Fin 6,
    if band i x ∧ band j y then (pattern i j:ℝ)/10 else 0

theorem density_eq {x y : ℝ} {a b : Fin 6} (ha : band a x) (hb : band b y) :
    density x y = (pattern a b:ℝ)/10 := by
  unfold density
  have hc (i j : Fin 6) : (band i x ∧ band j y) ↔ i = a ∧ j = b := by
    constructor
    · exact fun h => ⟨band_unique h.1 ha, band_unique h.2 hb⟩
    · rintro ⟨rfl,rfl⟩; exact ⟨ha,hb⟩
  simp_rw [hc, ite_and]
  simp

theorem density_nonneg_le (x y : ℝ) : 0 ≤ density x y ∧ density x y ≤ 31/10 := by
  by_cases hx : ∃ a : Fin 6, band a x
  · by_cases hy : ∃ b : Fin 6, band b y
    · obtain ⟨a,ha⟩ := hx
      obtain ⟨b,hb⟩ := hy
      rw [density_eq ha hb]
      have h : (pattern a b : ℝ) ≤ 31 := by exact_mod_cast pattern_bound a b
      exact ⟨by positivity,by linarith⟩
    · push Not at hy
      simp [density,hy]
      norm_num
  · push Not at hx
    simp [density,hx]
    norm_num

theorem field_eq_density (X y t r u : ℝ) :
    field X y t r u = if r ≤ (1-X)^2+(1-(y+t*u))^2 then density X (y+t*u) else 0 := by
  classical
  by_cases h : r ≤ (1-X)^2+(1-(y+t*u))^2
  · rw [ite_eq_left h]
    unfold density field
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hm : u ∈ occupied X y t ((j:ℝ)/6) (((j:ℝ)+1)/6) r ↔ band j (y+t*u) := by
      simp [occupied,band,h]
    change (if band i X then (pattern i j:ℝ)/10 else 0) *
      Slices.indicator (occupied X y t ((j:ℝ)/6) (((j:ℝ)+1)/6) r) u = _
    by_cases hi : band i X <;> by_cases hj : band j (y+t*u) <;>
      simp [Slices.indicator, Set.indicator, hm, hi, hj]
  · simp [field, h, Slices.indicator, occupied, Set.indicator]

theorem field_nonneg (X y t r u : ℝ) : 0 ≤ field X y t r u := by
  rw [field_eq_density]
  split_ifs
  · exact (density_nonneg_le ..).1
  · exact le_rfl

theorem field_support {X y t r u : ℝ} (h : field X y t r u ≠ 0) :
    (0 ≤ X ∧ X ≤ 1) ∧ (0 ≤ y+t*u ∧ y+t*u ≤ 1) ∧ r ≤ (1-X)^2+(1-(y+t*u))^2 := by
  have hr : r ≤ (1-X)^2+(1-(y+t*u))^2 := by
    by_contra hn
    exact h (by simp [field_eq_density, hn])
  have hw : density X (y+t*u) ≠ 0 := by simpa [field_eq_density,hr] using h
  have hex : ∃ i j : Fin 6, band i X ∧ band j (y+t*u) := by
    by_contra! hnone
    apply hw
    unfold density
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    simp [show ¬(band i X ∧ band j (y+t*u)) from fun v => hnone i j v.1 v.2]
  obtain ⟨_,_,hi,hj⟩ := hex
  exact ⟨band_board hi,band_board hj,hr⟩

/-- Every chord meets a unit-width board. If its swept part has shorter
horizontal projection [0,w], the same bound improves by the factor w. -/
theorem profile_le_projection (x y r u w : ℝ) (hw : 0 ≤ w)
    (hs : ∀ t, field (x+t) y t r u ≠ 0 → x+t ≤ w) :
    0 ≤ profile x y r u ∧ profile x y r u ≤ 31/10*w := by
  let g (t : ℝ) := field (x+t) y t r u
  let s := Icc (-x) (w-x)
  have hind : IntervalIntegrable (s.indicator (fun _ => (31/10:ℝ))) volume (-1) 1 :=
    (intervalIntegrable_iff).mpr ((intervalIntegrable_const (μ := volume) (a := -1) (b := 1)
      (c := (31/10:ℝ))).def'.indicator measurableSet_Icc)
  have hp (t : ℝ) : g t ≤ s.indicator (fun _ => (31/10:ℝ)) t := by
    by_cases h : g t = 0
    · rw [h]; exact Set.indicator_nonneg (fun _ _ => by norm_num) _
    have h₁ := (field_support h).1.1
    have h₂ := hs t h
    have hmem : t ∈ s := ⟨by linarith, by linarith⟩
    rw [Set.indicator_of_mem hmem]
    dsimp [g]
    rw [field_eq_density]
    split_ifs
    · exact (density_nonneg_le ..).2
    · norm_num
  change 0 ≤ (∫ t in (-1:ℝ)..1, g t) ∧ (∫ t in (-1:ℝ)..1, g t) ≤ _
  refine ⟨intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => field_nonneg ..), ?_⟩
  calc
    _ ≤ ∫ t in (-1:ℝ)..1, s.indicator (fun _ => (31/10:ℝ)) t :=
      intervalIntegral.integral_mono_on (by norm_num) (field_interval_integrable ..) hind (fun t _ => hp t)
    _ ≤ ∫ t : ℝ, s.indicator (fun _ => (31/10:ℝ)) t := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      exact setIntegral_le_integral
        ((integrableOn_const (μ := volume) (s := s) (C := (31/10:ℝ))
          (by simp [s, Real.volume_Icc])).integrable_indicator measurableSet_Icc) <|
        Filter.Eventually.of_forall (fun t => Set.indicator_nonneg (fun _ _ => by norm_num) t)
    _ = _ := by
      rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith : -x ≤ w-x)]
      simp only [smul_eq_mul]
      ring

theorem chord_cap (x y r u : ℝ) : 0 ≤ profile x y r u ∧ profile x y r u ≤ 31/10 := by
  simpa using profile_le_projection x y r u 1 (by norm_num) (fun _ h => (field_support h).1.2)

def radiusSq (x y : ℝ) := (1-x)^2+(1-y)^2

/-- In the transposed chart the matrix of cell weights is the same. -/
theorem density_swap (x y : ℝ) : density x y = density y x := by
  unfold density
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : band i y <;> by_cases hj : band j x <;> simp [hi,hj,pattern_symmetric j i]

noncomputable def axisProfile (x y : ℝ) (axis : Fin 2) (u : ℝ) : ℝ :=
  if axis = 0 then profile x y (radiusSq x y) u else profile y x (radiusSq x y) u

noncomputable def energy (x y : ℝ) : ℝ := angularEnergy (axisProfile x y)

theorem energy_swap (x y : ℝ) : energy x y = energy y x := by
  unfold energy angularEnergy axisProfile
  simp only [ite_true, ite_false, Fin.isValue, one_ne_zero]
  have hr : radiusSq x y = radiusSq y x := add_comm _ _
  rw [hr]
  simp_rw [add_comm ((profile x y (radiusSq y x) _)^2)]

theorem axis_integrable (x y : ℝ) (axis : Fin 2) :
    IntervalIntegrable (fun u => (axisProfile x y axis u)^2) volume (-1) 1 := by
  unfold axisProfile
  split_ifs <;> exact (squared_profile_bv _ _ _ _).intervalIntegrable (μ := volume) (Set.Subset.rfl)

/-- For roots sufficiently far from the northeast corner, the already-swept
part of every chord lies in a board strip of horizontal width at most 2/7. -/
theorem early_profile {x y r : ℝ} (hr : 74/49 ≤ r) (u : ℝ) :
    0 ≤ profile x y r u ∧ profile x y r u ≤ 31/35 := by
  have h := profile_le_projection x y r u (2/7) (by norm_num) (by
    intro t ht
    obtain ⟨⟨_,hX⟩,⟨hy,hY⟩,hc⟩ := field_support ht
    have hysq : (1-(y+t*u))^2 ≤ 1 := by
      nlinarith [mul_nonneg hy (show 0 ≤ 2-(y+t*u) by linarith)]
    by_contra! hgt
    have hp := mul_pos (show 0 < 5/7 - (1-(x+t)) by linarith)
      (show 0 < 5/7 + (1-(x+t)) by linarith)
    nlinarith)
  convert h using 2
  norm_num

theorem early_energy {x y : ℝ} (hr : 74/49 ≤ radiusSq x y) : energy x y ≤ 3844/1225 := by
  have hb (axis : Fin 2) (u : ℝ) :
      0 ≤ axisProfile x y axis u ∧ axisProfile x y axis u ≤ 31/35 := by
    unfold axisProfile
    split_ifs <;> exact early_profile hr u
  unfold energy angularEnergy
  calc
    _ ≤ ∫ _u in (-1:ℝ)..1, 2*(31/35:ℝ)^2 := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        ((axis_integrable x y 0).add (axis_integrable x y 1)) intervalIntegrable_const
      intro u _
      have h₀ := pow_le_pow_left₀ (hb 0 u).1 (hb 0 u).2 2
      have h₁ := pow_le_pow_left₀ (hb 1 u).1 (hb 1 u).2 2
      linarith
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num

theorem southwest_eighth {x y : ℝ} (hx : x ≤ 1/8) (hy : y ≤ 1/8) :
    energy x y < 82/25 := by
  apply lt_of_le_of_lt (early_energy ?_) (by norm_num)
  unfold radiusSq
  nlinarith [sq_nonneg (x-1/8),sq_nonneg (y-1/8)]

end Wavefront.ProfileCap
end Radial1505

/- RayJumpSum -/
namespace Radial1505
/-! Signed jumps for the actual positive rays from RayStripGeometry. -/

open Finset MeasureTheory
open NoThreeInLineWavefront
namespace Wavefront.RayGeometry

def orient (b : Bool) : Fin 6 ≃ Fin 6 := if b then Fin.revPerm else Equiv.refl _

private theorem orient_edges (b : Bool) (i : Fin 6) :
    lower b (orient b i) = (i:ℝ)/6 ∧ upper b (orient b i) = ((i:ℝ)+1)/6 := by
  cases b <;> fin_cases i <;> norm_num [lower, upper, orient, Fin.revPerm, Fin.rev]

noncomputable def edge (x y m : ℝ) (j : ℕ) : ℝ := x + ((j:ℝ)/6-y)/m

/-- The first value in a column is switched on at the left endpoint. -/
noncomputable def cut (x y m L : ℝ) (J j : ℕ) : ℝ :=
  if j ≤ J then L else edge x y m j

/-- Original integer height, after reflecting the coordinates. Rows below
the initial row and beyond the top edge have height zero. -/
def rowHeight (r s : Bool) (i : Fin 6) (J j : ℕ) : ℝ :=
  if h : J ≤ j ∧ j < 6 then (pattern (orient r i) (orient s ⟨j,h.2⟩) : ℝ) else 0

def previous (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => f j

private theorem sum_jumps (n : ℕ) (f w : ℕ → ℝ) (hf : f n = 0) :
    (∑ j ∈ range n, f j * (w j - w (j+1))) =
      ∑ j ∈ range (n+1), (f j - previous f j)*w j := by
  simp_rw [mul_sub, sub_mul, sum_sub_distrib]
  rw [sum_range_succ (fun j => f j*w j), hf, zero_mul, add_zero]
  rw [sum_range_succ' (fun j => previous f j*w j)]
  simp [previous]

private theorem width_diff (L R a b : ℝ) (hab : max L a ≤ max L b) :
    max (min R b - max L a) 0 =
      Ray.remainingWidth L R a - Ray.remainingWidth L R b := by
  unfold Ray.remainingWidth
  simp only [min_def,max_def] at *
  split_ifs at * <;> grind

/-- Every genuine finite cell contribution is bounded by the difference
of two successive clipped tail lengths in the paper's enlarged strip. -/
private theorem one_cell_le (r s : Bool) (x y m start : ℝ) (J : ℕ) (i j : Fin 6)
    (hm : 0 < m) (hy : (J:ℝ)/6 ≤ y)
    (hstart : start ≤ x + Ray.entry x y (corner r) (corner s) m) :
    let L := max start ((i:ℝ)/6)
    let R := ((i:ℝ)+1)/6
    let len := max (endTime r s x y m (orient r i) (orient s j) -
        beginTime r s x y m (orient r i) (orient s j)) 0
    len * (pattern (orient r i) (orient s j):ℝ) ≤
      rowHeight r s i J j * (Ray.remainingWidth L R (cut x y m L J j) -
        Ray.remainingWidth L R (cut x y m L J (j.val+1))) := by
  intro L R len
  have hlo := (orient_edges r i).1
  have hhi := (orient_edges r i).2
  have hbot := (orient_edges s j).1
  have htop := (orient_edges s j).2
  let e := endTime r s x y m (orient r i) (orient s j)
  let b := beginTime r s x y m (orient r i) (orient s j)
  have hbeg : 0 ≤ b ∧ Ray.entry x y (corner r) (corner s) m ≤ b ∧
      (i:ℝ)/6-x ≤ b ∧ ((j:ℝ)/6-y)/m ≤ b := by
    dsimp [b, beginTime]
    rw [hlo, hbot]
    grind
  have hend : e ≤ R-x ∧ e ≤ (((j:ℝ)+1)/6-y)/m := by
    dsimp [e, endTime, R]
    rw [hhi, htop]
    grind
  by_cases hj : J ≤ j.val
  · have row : rowHeight r s i J j = pattern (orient r i) (orient s j) := by
      simp [rowHeight,hj,j.isLt]
    have next : cut x y m L J (j.val+1) = edge x y m (j.val+1) := by
      simp [cut, show ¬j.val+1 ≤ J by omega]
    rw [row, next, mul_comm len]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hL : L ≤ x+b := max_le (by linarith [hbeg.2.1]) (by linarith [hbeg.2.2.1])
    have hleft : max L (cut x y m L J j) ≤ x+b := by
      apply max_le hL
      dsimp [cut]
      split_ifs
      · exact hL
      · dsimp [edge]
        linarith [hbeg.2.2.2]
    have hright : e+x ≤ min R (edge x y m (j.val+1)) := by
      apply le_min (by linarith [hend.1])
      simp only [edge,Nat.cast_succ]
      linarith [hend.2]
    have hmon : max L (cut x y m L J j) ≤ max L (edge x y m (j.val+1)) := by
      apply max_le (le_max_left _ _)
      dsimp [cut]
      split_ifs
      · exact le_max_left _ _
      · apply le_trans _ (le_max_right _ _)
        dsimp [edge]
        gcongr; simp
    rw [← width_diff _ _ _ _ hmon]
    exact max_le_max_right _ (by change e-b ≤ _; linarith)
  · have hje : (j:ℝ)+1 ≤ J := by exact_mod_cast (show j.val+1 ≤ J by omega)
    have ht : (((j:ℝ)+1)/6-y)/m ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hm.le
    have hn : len = 0 := max_eq_right (by change e-b ≤ 0; linarith [hend.2,hbeg.1])
    simp [hn,rowHeight,hj]

noncomputable def jumpUpper (r s : Bool) (start : ℝ) (J : ℕ)
    (whereCut : Fin 6 → ℕ → ℝ) : ℝ :=
  ∑ i : Fin 6, ∑ j ∈ range 7,
    let h := rowHeight r s i J
    (h j - previous h j) *
      Ray.remainingWidth (max start ((i:ℝ)/6)) (((i:ℝ)+1)/6) (whereCut i j)

private theorem column_bound (g : Fin 6 → ℝ) (h w W : ℕ → ℝ) (h6 : h 6 = 0)
    (hc : ∀ j : Fin 6, 10*g j ≤ h j*(w j-w (j.val+1)))
    (hd : ∀ j < 7, (0 < h j-previous h j → w j ≤ W j) ∧
      (h j-previous h j < 0 → W j ≤ w j)) :
    10*(∑ j, g j) ≤ ∑ j ∈ range 7, (h j-previous h j)*W j := by
  calc
    _ = ∑ j : Fin 6, 10*g j := mul_sum ..
    _ ≤ ∑ j : Fin 6, h j*(w j-w (j.val+1)) := sum_le_sum (fun j _ => hc j)
    _ = ∑ j ∈ range 6, h j*(w j-w (j+1)) := Fin.sum_univ_eq_sum_range
      (fun j => h j*(w j-w (j+1))) 6
    _ = ∑ j ∈ range 7, (h j-previous h j)*w j := sum_jumps 6 h w h6
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      have hB := hd j (mem_range.mp hj)
      rcases lt_trichotomy (h j-previous h j) 0 with hn | hz | hp
      · exact mul_le_mul_of_nonpos_left (hB.2 hn) hn.le
      · rw [hz, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hB.1 hp) hp.le

private theorem permute_sum (g : Fin 6 → Fin 6 → ℝ) (r s : Bool) :
    (∑ i, ∑ j, g i j) = ∑ i, ∑ j, g (orient r i) (orient s j) := by
  rw [Equiv.sum_comp (orient r) (fun i => ∑ j, g i (orient s j))]
  simp only [Equiv.sum_comp (orient s)]

private theorem cancel_ten (len w : ℝ) : 10*(len*(w/10)) = len*w := by ring

/-- Signed upper bound on the positive ray using a spatial-box lower
bound on the start and one crossing approximation per signed row jump.
For negative jumps only the ordering of the clipped widths is needed. -/
theorem ray_le_signed (r s : Bool) (x y m start : ℝ) (J : ℕ)
    (whereCut : Fin 6 → ℕ → ℝ) (hm : 0 < m) (hy : (J:ℝ)/6 ≤ y)
    (hstart : start ≤ x + Ray.entry x y (corner r) (corner s) m)
    (hcut : ∀ (i : Fin 6) (j : ℕ), j < 7 →
      let L := max start ((i:ℝ)/6)
      let R := ((i:ℝ)+1)/6
      let h := rowHeight r s i J
      let δ := h j - previous h j
      let realWidth := Ray.remainingWidth L R (cut x y m L J j)
      let boundWidth := Ray.remainingWidth L R (whereCut i j)
      (0 < δ → realWidth ≤ boundWidth) ∧ (δ < 0 → boundWidth ≤ realWidth)) :
    10 * (∫ t in (0:ℝ)..1, rayValue r s x y m t) ≤ jumpUpper r s start J whereCut := by
  rw [ray_integral_cells r s x y hm]
  let g (i j : Fin 6) := max (endTime r s x y m i j - beginTime r s x y m i j) 0 *
      ((pattern i j:ℝ)/10)
  change 10*(∑ i, ∑ j, g i j) ≤ _
  rw [permute_sum g r s, Finset.mul_sum]
  unfold jumpUpper
  apply sum_le_sum
  intro i _
  let L := max start ((i:ℝ)/6)
  let R := ((i:ℝ)+1)/6
  let w (j : ℕ) := Ray.remainingWidth L R (cut x y m L J j)
  let h := rowHeight r s i J
  apply column_bound (fun j => g (orient r i) (orient s j)) h w
    (fun j => Ray.remainingWidth L R (whereCut i j)) (by simp [h,rowHeight])
  · intro j
    dsimp only [g]
    rw [cancel_ten]
    exact one_cell_le r s x y m start J i j hm hy hstart
  · exact hcut i

end Wavefront.RayGeometry
end Radial1505

/- RaySamples -/
namespace Radial1505
/-! A uniform one-sided lattice sampling error for an actual reflected
wavefront ray. Closed endpoints allow lattice points on any matrix edge
or on the threshold circle. -/
open Finset MeasureTheory
namespace Wavefront.RaySamples
open RayGeometry NoThreeInLineWavefront

theorem lattice_count (S : Finset ℤ) (t h A B : ℝ) (hh : 0 < h)
    (hs : ∀ j ∈ S, A ≤ t+j*h ∧ t+j*h ≤ B) :
    (S.card:ℝ) ≤ max (B-A) 0/h+1 := by
  by_cases hn : S.Nonempty
  · let l := S.min' hn
    let b := S.max' hn
    have hL := hs l (S.min'_mem hn)
    have hB := hs b (S.max'_mem hn)
    have hsub : S ⊆ Icc l b := fun z hz => mem_Icc.mpr ⟨S.min'_le z hz,S.le_max' z hz⟩
    have hlb : l ≤ b := S.min'_le b (S.max'_mem hn)
    have hc : (S.card:ℤ) ≤ b+1-l := by
      rw [← Int.card_Icc_of_le l b (by omega)]
      exact_mod_cast card_le_card hsub
    have hc' : (S.card:ℝ) ≤ b+1-(l:ℝ) := by exact_mod_cast hc
    have hlen : (b:ℝ)-l ≤ max (B-A) 0/h := by
      apply (le_div_iff₀ hh).mpr
      apply le_trans _ (le_max_left _ _)
      linarith
    linarith
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
    positivity

private theorem reflected_band {r : Bool} (i : Fin 6) {z : ℝ}
    (h : (i:ℝ)/6 ≤ reflCoord r z ∧ reflCoord r z < ((i:ℝ)+1)/6) :
    lower r i ≤ z ∧ z ≤ upper r i := by
  cases r <;> simp only [reflCoord,lower,upper,ite_true,ite_false,Bool.false_eq_true] at * <;>
    constructor <;> linarith [h.1,h.2]

private theorem cell_point (r s : Bool) (x y m t : ℝ) (i j : Fin 6) (hm : 0 < m)
    (ht : 0 < t) (ht' : t ≤ 1) :
    cellContribution r s x y m t i j ≤
      if beginTime r s x y m i j ≤ t ∧ t ≤ endTime r s x y m i j
      then (pattern i j:ℝ)/10 else 0 := by
  classical
  let e := RayGeometry.slope s m
  let good := Slices.occupied (reflCoord r (x+t)) (reflCoord s y) t
    ((j:ℝ)/6) (((j:ℝ)+1)/6) (rootRadius r s x y)
  by_cases hx : (i:ℝ)/6 ≤ reflCoord r (x+t) ∧ reflCoord r (x+t) < ((i:ℝ)+1)/6
  · by_cases hy : e ∈ good
    · obtain ⟨hxl,hxu⟩ := reflected_band i hx
      have ey : reflCoord s y + t * e = reflCoord s (y+t*m) := by
        cases s <;> simp [e,RayGeometry.slope,reflCoord]; ring
      change (j:ℝ)/6 ≤ reflCoord s y + t*e ∧ reflCoord s y+t*e < ((j:ℝ)+1)/6 ∧
        rootRadius r s x y ≤ (1-reflCoord r (x+t))^2 + (1-(reflCoord s y+t*e))^2 at hy
      rw [ey] at hy
      obtain ⟨hyl,hyu⟩ := reflected_band j ⟨hy.1,hy.2.1⟩
      have hrad (X Y : ℝ) : (1-reflCoord r X)^2+(1-reflCoord s Y)^2 =
          (X-RayGeometry.corner r)^2+(Y-RayGeometry.corner s)^2 := by
        cases r <;> cases s <;> simp [reflCoord,RayGeometry.corner] <;> ring
      have hc := hy.2.2
      unfold rootRadius at hc
      rw [hrad,hrad, mul_comm t m] at hc
      have hent := (Ray.outside_iff x y (RayGeometry.corner r) (RayGeometry.corner s) m t ht).1 hc
      have htimes : beginTime r s x y m i j ≤ t ∧ t ≤ endTime r s x y m i j := by
        simp only [beginTime,endTime,max_le_iff,le_min_iff,div_le_iff₀ hm,le_div_iff₀ hm]
        exact ⟨⟨ht.le,hent,by linarith,by linarith⟩,ht',by linarith,by linarith⟩
      have hg : e ∈ good := by
        change _ ≤ _ ∧ _ < _ ∧ _ ≤ _
        rw [ey]
        exact hy
      change (if _ then _ else _) * Slices.indicator good e ≤ _
      simp [hx,hg,htimes,Slices.indicator]
    · change (if _ then _ else _) * Slices.indicator good e ≤ _
      simp only [Slices.indicator,Set.indicator_of_notMem hy,mul_zero]
      split_ifs <;> positivity
  · simp only [cellContribution,ite_eq_right hx,zero_mul]
    split_ifs <;> positivity

theorem ray_sample_le (r s : Bool) (x y m offset h : ℝ) (S : Finset ℤ)
    (hm : 0 < m) (hh : 0 < h) (hs : ∀ z ∈ S, 0 < offset+z*h ∧ offset+z*h ≤ 1) :
    (∑ z ∈ S, rayValue r s x y m (offset+z*h)) ≤
      (∫ t in (0:ℝ)..1, rayValue r s x y m t)/h + 541/10 := by
  classical
  let W (i j : Fin 6) := (pattern i j:ℝ)/10
  let L (i j : Fin 6) := max (endTime r s x y m i j - beginTime r s x y m i j) 0
  have cell (i j : Fin 6) :
      (∑ z ∈ S, cellContribution r s x y m (offset+z*h) i j) ≤ (L i j/h+1)*W i j := by
    let A := beginTime r s x y m i j
    let B := endTime r s x y m i j
    let D := S.filter (fun z : ℤ => A ≤ offset+z*h ∧ offset+z*h ≤ B)
    have hD := lattice_count D offset h A B hh (fun z hz => (mem_filter.mp hz).2)
    calc
      _ ≤ ∑ z ∈ S, if A ≤ offset+z*h ∧ offset+z*h ≤ B then W i j else 0 :=
        sum_le_sum (fun z hz => cell_point r s x y m _ i j hm (hs z hz).1 (hs z hz).2)
      _ = (D.card:ℝ)*W i j := by
        rw [← sum_filter]
        simp [D]
      _ ≤ _ := mul_le_mul_of_nonneg_right hD (by dsimp [W]; positivity)
  have hp : (∑ i, ∑ j, W i j) = 541/10 := by
    have ht : (∑ i, ∑ j,(pattern i j:ℝ)) = 541 := by exact_mod_cast pattern_total
    simp only [W,←sum_div,ht]
  have hsum : (∑ z ∈ S, rayValue r s x y m (offset+z*h)) =
      ∑ i, ∑ j, ∑ z ∈ S, cellContribution r s x y m (offset+z*h) i j := by
    change (∑ z ∈ S, ∑ i, ∑ j, cellContribution r s x y m (offset+z*h) i j) = _
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
  rw [hsum,ray_integral_cells r s x y hm]
  apply (sum_le_sum (fun i _ => sum_le_sum (fun j _ => cell i j))).trans_eq
  change (∑ i, ∑ j, (L i j/h+1)*W i j) = (∑ i, ∑ j, L i j*W i j)/h + 541/10
  simp_rw [add_mul,one_mul,div_mul_eq_mul_div, sum_add_distrib,←sum_div]
  rw [hp]

end Wavefront.RaySamples
end Radial1505

/- UniformDirections -/
namespace Radial1505
/-! Uniformity of the primitive-direction approximation for the true
two-axis density field, including the reflected half of each axis. -/
namespace Wavefront.UniformDirections
open NoThreeInLineWavefront ProfileCap Slices Set MeasureTheory

noncomputable def K : ℝ := (31/10)^2
noncomputable def V : ℝ := 4*(541/5)^2
noncomputable def C : ℝ := (K+V)*(Real.pi^2/6)^2+K*|harmonicErrorConstant|

private theorem half_bound (g : ℝ → ℝ)
    (hv : eVariationOn g (Icc 0 1) ≤ ENNReal.ofReal V) (hk : ∀ u, 0 ≤ g u ∧ g u ≤ K) :
    halfError g ≤ C := by
  have hfin : BoundedVariationOn g (Icc 0 1) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv
  have hvar : variationOnFromTo g (Icc 0 1) 0 1 ≤ V := by
    have h := (le_abs_self _).trans (variationOnFromTo.abs_le_eVariationOn hfin (a := 0) (b := 1))
    exact h.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hv).trans_eq
      (ENNReal.toReal_ofReal (by norm_num [V])))
  have hi : IntervalIntegrable g volume 0 1 :=
    hfin.intervalIntegrable (by rw [uIcc_of_le zero_le_one])
  have h0 := intervalIntegral.integral_nonneg (μ := volume) zero_le_one (fun u _ => (hk u).1)
  have hI : (∫ u in (0:ℝ)..1, g u) ≤ K := by
    have hc := intervalIntegral.integral_mono_on zero_le_one hi
      (intervalIntegrable_const (c := K)) (fun u _ => (hk u).2)
    simpa using hc
  unfold halfError C
  rw [abs_of_nonneg (hk 0).1,abs_of_nonneg h0]
  apply add_le_add (mul_le_mul_of_nonneg_right (add_le_add (hk 0).2 hvar) (sq_nonneg _))
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) h0).trans
    (mul_le_mul_of_nonneg_right hI (abs_nonneg _))

noncomputable def g (x y : ℝ) (axis : Fin 2) (u : ℝ) : ℝ := (axisProfile x y axis u)^2

theorem axis_primitive_bound (x y : ℝ) (axis : Fin 2) (N : ℕ) (hn : 0 < N) :
    |signedDirectionSum (g x y axis) N -
      (∫ u in (-1:ℝ)..1, g x y axis u)*(6/Real.pi^2*Real.log N)| ≤ 2*C+K := by
  let f := g x y axis
  have hv (S : Set ℝ) : eVariationOn f S ≤ ENNReal.ofReal V := by
    change eVariationOn (fun u => (axisProfile x y axis u)^2) S ≤ _
    by_cases h : axis = 0 <;> simp only [axisProfile,h,ite_true,ite_false] <;> exact squared_profile_variation ..
  have hk (u : ℝ) : 0 ≤ f u ∧ f u ≤ K := by
    refine ⟨sq_nonneg _,?_⟩
    dsimp [f,g,axisProfile]
    split_ifs <;> exact pow_le_pow_left₀ (chord_cap ..).1 (chord_cap ..).2 2
  have hv' : eVariationOn (fun u : ℝ => f (-u)) (Icc 0 1) ≤ ENNReal.ofReal V := by
    apply (eVariationOn.comp_le_of_antitoneOn f (s := Set.univ) Neg.neg
      (fun x _ y _ hxy => neg_le_neg hxy) (fun _ _ => Set.mem_univ _)).trans (hv Set.univ)
  have h := signed_angular_bv f (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hv _)) N hn
  have ha := half_bound f (hv _) hk
  have hb := half_bound _ hv' (fun u => hk (-u))
  rw [abs_of_nonneg (hk 0).1] at h
  exact h.trans (by linarith [(hk 0).2])

theorem two_axes (x y : ℝ) (N : ℕ) (hn : 0 < N) :
    |(signedDirectionSum (g x y 0) N + signedDirectionSum (g x y 1) N) -
      energy x y*(6/Real.pi^2*Real.log N)| ≤ 2*(2*C+K) := by
  have h₀ := axis_primitive_bound x y 0 N hn
  have h₁ := axis_primitive_bound x y 1 N hn
  have he : energy x y = (∫ u in (-1:ℝ)..1, g x y 0 u)+(∫ u in (-1:ℝ)..1, g x y 1 u) :=
    intervalIntegral.integral_add (axis_integrable x y 0) (axis_integrable x y 1)
  rw [he,add_mul,add_sub_add_comm]
  exact (abs_add_le ..).trans (by linarith)

end Wavefront.UniformDirections
end Radial1505
