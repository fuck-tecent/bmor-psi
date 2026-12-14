import Conjectures.NoThreeInLine.Density1505AllLargeN.Mass
import Conjectures.NoThreeInLine.Density1505AllLargeN.Interpolation

/- Adapted and reorganized from cptdavijones, DensityGain, Apache 2.0,
Goldbach proofs revision 3f9c8ada1527e3ae6819831fde38412dd94bef5d.
Thomas Prellberg, arXiv 2612.12629v1. This variant uses a sharper angular
certificate, a different scale, adjusted point bounds and new extraction. -/

/- GridProfile -/
namespace Radial1505
/-! The density and radial order at the midpoint of each actual grid
site, together with a discrete chord bound for the two ray directions. -/
namespace Wavefront.GridProfile
open NoThreeInLineWavefront ProfileCap Slices Angular JointScan SweepApplication
open RayGeometry ChordBridge Finset

noncomputable def mid (n i : ℕ) : ℝ := ((i:ℝ)+1/2)/n

theorem mid_band {k : ℕ} (hk : 0 < k) (i : Fin (6*k)) : band (cell i) (mid (6*k) i) := by
  have hmid : 0 ≤ 6*mid (6*k) i := by unfold mid; positivity
  have he : ⌊6*mid (6*k) i⌋₊ = (cell i).val := by
    simpa [mid] using midpoint_cell hk i
  have hf := (Nat.floor_eq_iff hmid).1 he
  exact ⟨by linarith [hf.1], by linarith [hf.2]⟩

theorem actual_mass {k : ℕ} (hk : 0 < k) {z : Point} (hz : z ∈ board (6*k)) :
    weight k z = SweepApplication.scale * density (mid (6*k) z.1) (mid (6*k) z.2)/(6*(k:ℝ)) := by
  have h : z.1 < 6*k ∧ z.2 < 6*k := by simpa [board] using hz
  rw [density_eq (mid_band hk ⟨z.1,h.1⟩) (mid_band hk ⟨z.2,h.2⟩)]
  simp [weight,h,siteMass]
  ring

theorem radius_key {n : ℕ} (hn : 0 < n) {z : Point} (hz : z ∈ board n) :
    (radiusKey n z:ℝ) = (2*(n:ℝ))^2 * radiusSq (mid n z.1) (mid n z.2) := by
  have h : z.1 < n ∧ z.2 < n := by simpa [board] using hz
  have h1 : 2*z.1+1 ≤ 2*n := by omega
  have h2 : 2*z.2+1 ≤ 2*n := by omega
  simp only [radiusKey,Nat.cast_add,Nat.cast_pow,Nat.cast_sub h1,Nat.cast_sub h2,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,radiusSq,mid]
  field_simp

theorem earlier_radius {n : ℕ} (hn : 0 < n) {p q : Point} (hp : p ∈ board n) (hq : q ∈ board n)
    (ho : radiusKey n p ≤ radiusKey n q) :
    radiusSq (mid n p.1) (mid n p.2) ≤ radiusSq (mid n q.1) (mid n q.2) := by
  have hh : (radiusKey n p:ℝ) ≤ (radiusKey n q:ℝ) := by exact_mod_cast ho
  rw [radius_key hn hp,radius_key hn hq] at hh
  exact le_of_mul_le_mul_left hh (by positivity)

theorem chord_sample (x y m h : ℝ) (neg : Bool) (R L : Finset ℤ)
    (hm : 0 < m) (hh : 0 < h) (hr : ∀ z ∈ R, 0 < (z:ℝ)*h ∧ (z:ℝ)*h ≤ 1)
    (hl : ∀ z ∈ L, 0 < (z:ℝ)*h ∧ (z:ℝ)*h ≤ 1) :
    (∑ z ∈ R, rayValue false neg (reflCoord false x) (reflCoord neg y) m (z*h)) +
    (∑ z ∈ L, rayValue true (!neg) (reflCoord true x) (reflCoord (!neg) y) m (z*h)) ≤
      profile x y (radiusSq x y) (signedSlope neg m)/h + 541/5 := by
  have r := RaySamples.ray_sample_le false neg (reflCoord false x) (reflCoord neg y) m 0 h R hm hh
    (by simpa only [zero_add] using hr)
  have l := RaySamples.ray_sample_le true (!neg) (reflCoord true x) (reflCoord (!neg) y) m 0 h L hm hh
    (by simpa only [zero_add] using hl)
  simp only [zero_add] at r l
  rw [profile_eq_rays,add_div]
  unfold rayIntegralAt
  linarith

noncomputable def ahead (reverse : Bool) (x t : ℝ) : ℝ :=
  if reverse then x-t else x+t

theorem ray_as_density (r s : Bool) (x y m t : ℝ) :
    rayValue r s (reflCoord r x) (reflCoord s y) m t =
      if radiusSq x y ≤ radiusSq (ahead r x t) (ahead s y (t*m)) then
        density (ahead r x t) (ahead s y (t*m)) else 0 := by
  have hx : reflCoord r (reflCoord r x + t) = ahead r x t := by
    cases r <;> simp [reflCoord,ahead]; ring
  have hy : reflCoord s (reflCoord s y) + t*RayGeometry.slope s m = ahead s y (t*m) := by
    cases s <;> simp [reflCoord,ahead,RayGeometry.slope]; ring
  have hr : rootRadius r s (reflCoord r x) (reflCoord s y) = radiusSq x y := by
    cases r <;> cases s <;> simp [rootRadius,radiusSq,reflCoord]
  simp only [rayValue,field_eq_density,hx,hy,hr,radiusSq]
  split_ifs with hc
  · exact (ite_eq_left hc).symm
  · exact (ite_eq_right hc).symm

theorem sample_weight {k : ℕ} (hk : 0 < k) {p z : Point} (hp : p ∈ board (6*k))
    (hz : z ∈ board (6*k)) (ho : radiusKey (6*k) p ≤ radiusKey (6*k) z)
    (r s : Bool) (m t : ℝ) (hx : mid (6*k) z.1 = ahead r (mid (6*k) p.1) t)
    (hy : mid (6*k) z.2 = ahead s (mid (6*k) p.2) (t*m)) :
    weight k z = SweepApplication.scale/(6*(k:ℝ)) *
      rayValue r s (reflCoord r (mid (6*k) p.1)) (reflCoord s (mid (6*k) p.2)) m t := by
  rw [actual_mass hk hz,ray_as_density,← hx,← hy,ite_eq_left (earlier_radius (by omega) hp hz ho)]
  ring

def points_on_ray (n : ℕ) (p : Point) (r s : Bool) (m h : ℝ) (S : Finset ℤ) (z : ℤ → Point) : Prop :=
  ∀ j ∈ S, z j ∈ board n ∧ radiusKey n p ≤ radiusKey n (z j) ∧
    (0 < (j:ℝ)*h ∧ (j:ℝ)*h ≤ 1) ∧
    mid n (z j).1 = ahead r (mid n p.1) (j*h) ∧
    mid n (z j).2 = ahead s (mid n p.2) (j*h*m)

/-- The mass of any earlier grid sites on a line parametrized by the two
integer half-rays is bounded by the true chord over the dominant step
plus an explicit error independent of the direction and the root. -/
theorem earlier_line_mass {k d : ℕ} (hk : 0 < k) (hd : 0 < d) {p : Point}
    (hp : p ∈ board (6*k)) (neg : Bool) {m : ℝ} (hm : 0 < m)
    (R L : Finset ℤ) (right left : ℤ → Point)
    (hr : points_on_ray (6*k) p false neg m (d/(6*(k:ℝ))) R right)
    (hl : points_on_ray (6*k) p true (!neg) m (d/(6*(k:ℝ))) L left) :
    (∑ j ∈ R, weight k (right j)) + (∑ j ∈ L, weight k (left j)) ≤
      let x := mid (6*k) p.1
      let y := mid (6*k) p.2
      SweepApplication.scale * profile x y (radiusSq x y) (signedSlope neg m)/d +
        (541/5)*SweepApplication.scale/(6*(k:ℝ)) := by
  let x := mid (6*k) p.1
  let y := mid (6*k) p.2
  let h := (d:ℝ)/(6*(k:ℝ))
  let c := SweepApplication.scale/(6*(k:ℝ))
  have hsum (r s : Bool) (S : Finset ℤ) (z : ℤ → Point) (hs : points_on_ray (6*k) p r s m h S z) :
      (∑ j ∈ S, weight k (z j)) = c*∑ j ∈ S, rayValue r s (reflCoord r x) (reflCoord s y) m (j*h) := by
    rw [mul_sum]
    exact sum_congr rfl fun j hj => sample_weight hk hp (hs j hj).1 (hs j hj).2.1 r s m _
      (hs j hj).2.2.2.1 (hs j hj).2.2.2.2
  rw [hsum false neg R right hr,hsum true (!neg) L left hl,← mul_add]
  have hch := chord_sample x y m h neg R L hm (by dsimp [h]; positivity)
    (fun j hj => (hr j hj).2.2.1) (fun j hj => (hl j hj).2.2.1)
  apply (mul_le_mul_of_nonneg_left hch (by dsimp [c,SweepApplication.scale]; positivity)).trans_eq
  dsimp only [c,h,x,y]
  field_simp

end Wavefront.GridProfile
end Radial1505

/- GridLineSampling -/
namespace Radial1505
/-! Sampling both sides of any integer line through a fixed board point.
The point sets may include ties in the radial order. -/
namespace Wavefront.GridLineSampling
open JointScan GridProfile SweepApplication Slices ProfileCap Finset

def lattice (p : Point) (d : ℕ) (b t : ℤ) : Point :=
  (((p.1:ℤ)+d*t).toNat,((p.2:ℤ)+b*t).toNat)

theorem horizontal_mass {k d : ℕ} (hk : 0 < k) (hd : 0 < d) {b : ℤ} (hb : b ≠ 0)
    {p : Point} (hp : p ∈ board (6*k)) (S : Finset Point) (param : Point → ℤ)
    (hs : ∀ z ∈ S, z ∈ board (6*k) ∧ radiusKey (6*k) p ≤ radiusKey (6*k) z)
    (hx : ∀ z ∈ S, (z.1:ℤ) = p.1+(d:ℤ)*param z)
    (hy : ∀ z ∈ S, (z.2:ℤ) = p.2+b*param z)
    (hz : ∀ z ∈ S, param z ≠ 0) :
    (∑ z ∈ S, weight k z) ≤
      scale * profile (mid (6*k) p.1) (mid (6*k) p.2)
        (radiusSq (mid (6*k) p.1) (mid (6*k) p.2)) ((b:ℝ)/d) / d +
      (541/5)*scale/(6*(k:ℝ)) := by
  classical
  let R := S.filter fun z => 0 < param z
  let L := S.filter fun z => ¬0 < param z
  let pos := R.image param
  let neg := L.image fun z => -(param z)
  let n := 6*k
  let step : ℝ := d/(6*(k:ℝ))
  let m : ℝ := (b.natAbs:ℝ)/d
  let s := decide (b < 0)
  have hn : (0:ℝ) < 6*k := by positivity
  have hdr : (0:ℝ) < d := by exact_mod_cast hd
  have hbs : (0:ℝ) < b.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hb
  have hpar (z : Point) (h : z ∈ S) : lattice p d b (param z) = z := by
    simp [lattice,← hx z h,← hy z h]
  have hpol (z : Point) (h : z ∈ S) :
      (z.1:ℝ) = p.1 + (d:ℝ)*(param z:ℝ) ∧ (z.2:ℝ) = p.2 + (b:ℝ)*(param z:ℝ) := by
    exact ⟨by exact_mod_cast hx z h,by exact_mod_cast hy z h⟩
  have hmid (z : Point) (h : z ∈ S) :
      mid n z.1 = mid n p.1 + (param z:ℝ)*step ∧
      mid n z.2 = mid n p.2 + (param z:ℝ)*step*((b:ℝ)/d) := by
    obtain ⟨h1,h2⟩ := hpol z h
    simp only [n,mid,Nat.cast_mul,Nat.cast_ofNat,step,h1,h2]
    constructor <;> field_simp <;> ring
  have hbound (z : Point) (h : z ∈ S) :
      -(1:ℝ) ≤ (param z:ℝ)*step ∧ (param z:ℝ)*step ≤ 1 := by
    have h1 : p.1 < 6*k := (show p.1 < 6*k ∧ p.2 < 6*k by simpa [board] using hp).1
    have h2 : z.1 < 6*k := (show z.1 < 6*k ∧ z.2 < 6*k by simpa [board] using (hs z h).1).1
    have hr1 : (p.1:ℝ) < 6*k := by exact_mod_cast h1
    have hr2 : (z.1:ℝ) < 6*k := by exact_mod_cast h2
    have hz0 : (0:ℝ) ≤ z.1 := by positivity
    have hp0 : (0:ℝ) ≤ p.1 := by positivity
    unfold step
    rw [← mul_div_assoc]
    constructor
    · apply (le_div_iff₀ hn).2
      linarith [(hpol z h).1,mul_comm (d:ℝ) (param z:ℝ)]
    · apply (div_le_iff₀ hn).2
      linarith [(hpol z h).1,mul_comm (d:ℝ) (param z:ℝ)]
  have hslope : Angular.signedSlope s m = (b:ℝ)/d := by
    dsimp [s,m,Angular.signedSlope]
    by_cases h : b < 0
    · have he : (b.natAbs:ℤ) = -b := by omega
      have hh := congrArg (fun z : ℤ => (z:ℝ)) he
      simp only [Int.cast_natCast,Int.cast_neg] at hh
      simp [h,hh,neg_div]
    · have he : (b.natAbs:ℤ) = b := by omega
      have hh := congrArg (fun z : ℤ => (z:ℝ)) he
      simp only [Int.cast_natCast] at hh
      simp [h,hh]
  have hsecond (u a : ℝ) : ahead s u (a*m) = u+a*((b:ℝ)/d) ∧
      ahead (!s) u (-(a*m)) = u+a*((b:ℝ)/d) := by
    rw [← hslope]
    cases s <;> simp [ahead,Angular.signedSlope] <;> ring
  have hpos : points_on_ray n p false s m step pos (lattice p d b) := by
    rintro j hj
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hj
    obtain ⟨h,hh⟩ := mem_filter.mp hz'
    rw [hpar z h]
    have ht : (0:ℝ) < param z := by exact_mod_cast hh
    exact ⟨(hs z h).1,(hs z h).2,⟨mul_pos ht (div_pos hdr hn),(hbound z h).2⟩,
      (hmid z h).1,(hmid z h).2.trans (hsecond _ _).1.symm⟩
  have hneg : points_on_ray n p true (!s) m step neg (fun j => lattice p d b (-j)) := by
    rintro j hj
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hj
    obtain ⟨h,hh⟩ := mem_filter.mp hz'
    simp only [neg_neg,hpar z h,Int.cast_neg,neg_mul]
    have ht : (param z:ℝ) < 0 := by exact_mod_cast lt_of_le_of_ne (le_of_not_gt hh) (hz z h)
    refine ⟨(hs z h).1,(hs z h).2,⟨neg_pos.mpr (mul_neg_of_neg_of_pos ht (div_pos hdr hn)),by linarith [(hbound z h).1]⟩,?_,?_⟩
    · simpa [ahead] using (hmid z h).1
    · exact (hmid z h).2.trans (hsecond _ _).2.symm
  have h := earlier_line_mass hk hd hp s (div_pos hbs hdr) pos neg _ _ hpos hneg
  rw [hslope] at h
  convert h using 1
  have hi {x y : Point} (hx' : x ∈ S) (hy' : y ∈ S) (he : param x = param y) : x = y := by
    rw [← hpar x hx',he,hpar y hy']
  rw [show (∑ j ∈ pos, weight k (lattice p d b j)) = ∑ z ∈ R, weight k z by
    dsimp only [pos]
    rw [sum_image (fun x hx' y hy' he => hi (mem_filter.mp hx').1 (mem_filter.mp hy').1 he)]
    exact sum_congr rfl fun z h => congrArg (weight k) (hpar z (mem_filter.mp h).1)]
  rw [show (∑ j ∈ neg, weight k (lattice p d b (-j))) = ∑ z ∈ L, weight k z by
    dsimp only [neg]
    rw [sum_image (fun x hx' y hy' he => hi (mem_filter.mp hx').1 (mem_filter.mp hy').1 (neg_inj.mp he))]
    exact sum_congr rfl fun z h => by rw [neg_neg,hpar z (mem_filter.mp h).1]]
  exact (sum_filter_add_sum_filter_not ..).symm

end Wavefront.GridLineSampling
end Radial1505

/- GridDirectionalRisk -/
namespace Radial1505
/-! Earlier sites grouped by primitive signed lattice directions.
Uniform error in the sum of their squared masses. -/
namespace Wavefront.GridDirectionalRisk
open JointScan GridProfile GridLineSampling Slices ProfileCap SweepApplication Finset

noncomputable def sites (k : ℕ) (p : Point) (d : ℕ) (b : ℤ) : Finset Point := by
  classical
  exact ((board (6*k)).erase p).filter fun z =>
    radiusKey (6*k) p ≤ radiusKey (6*k) z ∧ ∃ t : ℤ,
      (z.1:ℤ) = p.1 + (d:ℤ)*t ∧ (z.2:ℤ) = p.2 + b*t

noncomputable def mass (k : ℕ) (p : Point) (d : ℕ) (b : ℤ) :=
  ∑ z ∈ sites k p d b, weight k z

def directions (d : ℕ) : Finset ℤ :=
  ((Icc (-(d:ℤ)) d).filter fun b => b.natAbs.Coprime d).erase 0

noncomputable def leading (k : ℕ) (p : Point) (d : ℕ) (b : ℤ) :=
  let x := mid (6*k) p.1
  let y := mid (6*k) p.2
  scale * profile x y (radiusSq x y) ((b:ℝ)/d)

theorem mass_le {k d : ℕ} (hk : 0 < k) (hd : 0 < d) {p : Point}
    (hp : p ∈ board (6*k)) {b : ℤ} (hb : b ≠ 0) :
    mass k p d b ≤ leading k p d b/d + (541/5)*scale/(6*(k:ℝ)) := by
  classical
  let S := sites k p d b
  have h (z : Point) (hz : z ∈ S) :
      (z ≠ p ∧ z ∈ board (6*k)) ∧ radiusKey (6*k) p ≤ radiusKey (6*k) z ∧
      ∃ t : ℤ, (z.1:ℤ) = p.1 + (d:ℤ)*t ∧ (z.2:ℤ) = p.2 + b*t := by
    simpa [S,sites] using hz
  let t (z : Point) := if hz : z ∈ S then ((h z hz).2.2).choose else 0
  have ht (z : Point) (hz : z ∈ S) :
      (z.1:ℤ) = p.1 + (d:ℤ)*t z ∧ (z.2:ℤ) = p.2 + b*t z := by
    simpa [t,hz] using ((h z hz).2.2).choose_spec
  apply horizontal_mass hk hd hb hp S t (fun z hz => ⟨(h z hz).1.2,(h z hz).2.1⟩)
    (fun z hz => (ht z hz).1) (fun z hz => (ht z hz).2)
  intro z hz h0
  have hh := ht z hz
  simp [h0] at hh
  exact (h z hz).1.1 (Prod.ext hh.1 hh.2)

theorem dir_count {d : ℕ} (hd : 0 < d) : ((directions d).card:ℝ) ≤ 3*d := by
  have hsub : directions d ⊆ Icc (-(d:ℤ)) d :=
    (erase_subset ..).trans (filter_subset ..)
  have hc := card_le_card hsub
  rw [Int.card_Icc] at hc
  exact_mod_cast (show (directions d).card ≤ 3*d by omega)

noncomputable def K : ℝ := scale*(31/10)
noncomputable def E : ℝ := (541/5)*scale
noncomputable def error : ℝ := 3*(2*K*E+E^2)

noncomputable def squares (k : ℕ) (p : Point) : ℝ :=
  ∑ d ∈ Ioc 0 (6*k), ∑ b ∈ directions d, (mass k p d b)^2

theorem squares_horizontal {k : ℕ} (hk : 0 < k) {p : Point} (hp : p ∈ board (6*k)) :
    squares k p ≤ scale^2 * NoThreeInLineWavefront.signedDirectionSum
      (UniformDirections.g (mid (6*k) p.1) (mid (6*k) p.2) 0) (6*k) + error := by
  classical
  let f := UniformDirections.g (mid (6*k) p.1) (mid (6*k) p.2) 0
  have hsc : 0 ≤ scale := by norm_num [scale]
  have hr := NoThreeInLineWavefront.discrete_direction_square_error (6*k) (by omega)
    directions (mass k p) (leading k p) 3 K E (by dsimp [K]; positivity)
    (by dsimp [E]; positivity) (fun d hd => dir_count (mem_Ioc.mp hd).1)
  have hd := hr (by
    intro d hd b hb
    have hcap := chord_cap (mid (6*k) p.1) (mid (6*k) p.2)
      (radiusSq (mid (6*k) p.1) (mid (6*k) p.2)) ((b:ℝ)/d)
    exact ⟨sum_nonneg (fun z _ => weight_nonneg k z),mul_nonneg hsc hcap.1,
      mul_le_mul_of_nonneg_left hcap.2 hsc, by
        simpa [E] using mass_le hk (mem_Ioc.mp hd).1 hp (ne_of_mem_erase hb)⟩)
  apply hd.trans (add_le_add_left _ _)
  unfold NoThreeInLineWavefront.signedDirectionSum
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  let full := (Icc (-(d:ℤ)) d).filter (fun b => b.natAbs.Coprime d)
  calc
    _ ≤ ∑ b ∈ full, (leading k p d b / d)^2 :=
      sum_le_sum_of_subset_of_nonneg (erase_subset ..) (fun _ _ _ => sq_nonneg _)
    _ = _ := by
      rw [sum_div,mul_sum]
      apply sum_congr rfl
      intro z _
      simp [leading,UniformDirections.g,axisProfile]
      ring

theorem squares_two_axes {k : ℕ} (hk : 0 < k) {p : Point} (hp : p ∈ board (6*k)) :
    squares k p + squares k p.swap ≤
      scale^2 * (energy (mid (6*k) p.1) (mid (6*k) p.2) *
        (6/Real.pi^2*Real.log (6*(k:ℝ)))) + (2*error+scale^2*(2*(2*UniformDirections.C+UniformDirections.K))) := by
  have hs : p.swap ∈ board (6*k) := by simpa [board,and_comm] using hp
  have h₀ := squares_horizontal hk hp
  have h₁ := squares_horizontal hk hs
  let x := mid (6*k) p.1
  let y := mid (6*k) p.2
  have he : UniformDirections.g y x 0 = UniformDirections.g x y 1 := by
    funext u
    simp [UniformDirections.g,axisProfile,radiusSq,add_comm]
  change squares k p.swap ≤ scale^2*NoThreeInLineWavefront.signedDirectionSum (UniformDirections.g y x 0) (6*k) + error at h₁
  rw [he] at h₁
  have h := (abs_le.mp (UniformDirections.two_axes x y (6*k) (by omega))).2
  push_cast at h
  have hc := mul_le_mul_of_nonneg_left h (sq_nonneg scale)
  dsimp only [x,y] at *
  linarith

end Wavefront.GridDirectionalRisk
end Radial1505

/- GridDirectionCover -/
namespace Radial1505
/-! Every pair of earlier collinear sites is covered by one of the
finite primitive direction classes, or by the row or column of its root. -/
namespace Wavefront.GridDirectionCover
open JointScan JointScan.Paper GridDirectionalRisk Finset

abbrev Index := (_d : ℕ) × ℤ
abbrev Dir := Option Index

def indices (n : ℕ) : Finset Dir :=
  insert none (((Ioc 0 n).sigma directions).image some)

def orient (swap : Bool) (p : Point) : Point := if swap then p.swap else p

@[simp] theorem orient_twice (s : Bool) (p : Point) : orient s (orient s p) = p := by
  cases s <;> rfl

@[simp] theorem orient_board (s : Bool) (n : ℕ) (p : Point) :
    orient s p ∈ board n ↔ p ∈ board n := by cases s <;> simp [orient,board,and_comm]

@[simp] theorem orient_key (s : Bool) (n : ℕ) (p : Point) :
    radiusKey n (orient s p) = radiusKey n p := by cases s <;> simp [orient,radiusKey,add_comm]

noncomputable def flat (k : ℕ) (p : Point) : Dir → Finset Point
  | none => (board (6*k)).filter (fun z => z.2 = p.2)
  | some ⟨d,b⟩ => sites k p d b

noncomputable def family (k : ℕ) (p : Point) (j : Bool × Dir) : Finset Point :=
  (flat k (orient j.1 p) j.2).image (orient j.1)

private theorem mem_family {k : ℕ} {p z : Point} {s : Bool} {j : Dir}
    (h : orient s z ∈ flat k (orient s p) j) : z ∈ family k p (s,j) :=
  mem_image.mpr ⟨orient s z,h,orient_twice s z⟩

def Early (n : ℕ) (p z : Point) : Prop :=
  z ≠ p ∧ z ∈ board n ∧ radiusKey n p ≤ radiusKey n z

theorem early_orient {n : ℕ} {p z : Point} (s : Bool) (h : Early n p z) :
    Early n (orient s p) (orient s z) :=
  ⟨(fun he => h.1 (by simpa using congrArg (orient s) he)),(orient_board ..).2 h.2.1,by simpa using h.2.2⟩

private def inc (p z : Point) (u v : ℤ) := ∃ t : ℤ,
  (z.1:ℤ) = p.1 + u*t ∧ (z.2:ℤ) = p.2 + v*t

private theorem swap_inc {p z : Point} {u v : ℤ} (h : inc p z u v) : inc p.swap z.swap v u :=
  h.imp fun _ he => ⟨he.2,he.1⟩

private theorem horiz {k : ℕ} {p z w : Point} (hp : p ∈ board (6*k))
    (hz : Early (6*k) p z) (hw : Early (6*k) p w)
    {u v : ℤ} (hg : Int.gcd u v = 1) (hle : v.natAbs ≤ u.natAbs)
    (hz' : inc p z u v) (hw' : inc p w u v) :
    ∃ j ∈ indices (6*k), z ∈ flat k p j ∧ w ∈ flat k p j := by
  classical
  by_cases hv : v = 0
  · refine ⟨none,mem_insert_self ..,?_,?_⟩
    · obtain ⟨t,_,ht⟩ := hz'
      exact mem_filter.mpr ⟨hz.2.1,by simpa [hv] using ht⟩
    · obtain ⟨t,_,ht⟩ := hw'
      exact mem_filter.mpr ⟨hw.2.1,by simpa [hv] using ht⟩
  have hu : 0 < u.natAbs := lt_of_lt_of_le (Int.natAbs_pos.mpr hv) hle
  obtain ⟨t,hx,hy⟩ := hz'
  have ht : t ≠ 0 := by
    intro he
    apply hz.1
    apply Prod.ext <;> [simpa [he] using hx; simpa [he] using hy]
  have hz1 : z.1 < 6*k := (show z.1 < 6*k ∧ z.2 < 6*k by simpa [board] using hz.2.1).1
  have hp1 : p.1 < 6*k := (show p.1 < 6*k ∧ p.2 < 6*k by simpa [board] using hp).1
  have hlen : u.natAbs ≤ 6*k := by
    have he : u*t = (z.1:ℤ)-p.1 := by linarith
    have hh : u.natAbs*t.natAbs ≤ 6*k := by rw [←Int.natAbs_mul,he]; omega
    exact (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr ht)).trans hh
  let b := if 0 ≤ u then v else -v
  have hbn : b.natAbs = v.natAbs := by dsimp [b]; split_ifs <;> simp
  have hc : b.natAbs.Coprime u.natAbs := by
    rw [hbn,Nat.coprime_comm]
    exact hg
  have hb₀ : b ≠ 0 := by dsimp [b]; split_ifs <;> simp [hv]
  have hdir : b ∈ directions u.natAbs := by
    simp only [directions,mem_erase,mem_filter,mem_Icc]
    exact ⟨hb₀,⟨by omega,by omega⟩,hc⟩
  let i : Index := ⟨u.natAbs,b⟩
  have member (a : Point) (ha : Early (6*k) p a) (hh : inc p a u v) : a ∈ flat k p (some i) := by
    obtain ⟨l,h1,h2⟩ := hh
    apply mem_filter.mpr
    refine ⟨mem_erase.mpr ⟨ha.1,ha.2.1⟩,ha.2.2,?_⟩
    by_cases h : 0 ≤ u
    · have he : (u.natAbs:ℤ) = u := by omega
      use l
      simpa [i,b,h,he] using And.intro h1 h2
    · have he : (u.natAbs:ℤ) = -u := by omega
      use -l
      simpa [i,b,h,he] using And.intro h1 h2
  exact ⟨some i,mem_insert_of_mem (mem_image_of_mem some (mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hu,hlen⟩,hdir⟩)),
    member z hz ⟨t,hx,hy⟩,member w hw hw'⟩

private def liftPoint (p : Point) : ℤ × ℤ := (p.1,p.2)

theorem covers {k : ℕ} {p z w : Point} (hp : p ∈ board (6*k))
    (hz : Early (6*k) p z) (hw : Early (6*k) p w) (hc : col p z w) :
    ∃ j ∈ (univ : Finset Bool) ×ˢ indices (6*k),
      z ∈ family k p j ∧ w ∈ family k p j := by
  have hne : liftPoint p ≠ liftPoint z := by
    intro he
    exact hz.1 (Prod.ext (by have := congrArg Prod.fst he; dsimp [liftPoint] at this; omega)
      (by have := congrArg Prod.snd he; dsimp [liftPoint] at this; omega))
  obtain ⟨⟨u,v⟩,c,_,hg,hc'⟩ := GridLines.parametrization (liftPoint p) (liftPoint z) hne
  have rep (q : Point) (h : col p z q) : inc p q u v := by
    have he := hc' (liftPoint q) h
    exact ⟨c (liftPoint q),(congrArg Prod.fst he).symm,(congrArg Prod.snd he).symm⟩
  have hz' := rep z (by simp [col,mul_comm])
  have hw' := rep w hc
  rcases le_total v.natAbs u.natAbs with h | h
  · obtain ⟨i,hi,h1,h2⟩ := horiz hp hz hw hg h hz' hw'
    exact ⟨(false,i),mem_product.mpr ⟨mem_univ _,hi⟩,mem_family (s := false) h1,mem_family (s := false) h2⟩
  · have hg' : Int.gcd v u = 1 := (Int.gcd_comm ..).trans hg
    obtain ⟨i,hi,h1,h2⟩ := horiz ((orient_board true ..).2 hp) (early_orient true hz)
      (early_orient true hw) hg' h (swap_inc hz') (swap_inc hw')
    exact ⟨(true,i),mem_product.mpr ⟨mem_univ _,hi⟩,mem_family (s := true) h1,mem_family (s := true) h2⟩

end Wavefront.GridDirectionCover
end Radial1505

/- PairFamilyBound -/
namespace Radial1505
/-! An upper bound for the actual ordered sum over collinear pairs.
Directions may overlap on sector boundaries. -/
namespace Wavefront.PairFamilyBound
open JointScan JointScan.Paper Finset

noncomputable def indicator (s : Finset Point) (m : Point → ℝ) (z : Point) : ℝ :=
  if z ∈ s then m z else 0

noncomputable def partners (p z : Point) (m : Point → ℝ) (t : List Point) : ℝ := by
  classical
  exact (t.map fun w => if col p z w then m w else 0).sum

noncomputable def pairMass (p : Point) (m : Point → ℝ) : List Point → ℝ
  | [] => 0
  | z :: t => m z * partners p z m t + pairMass p m t

private theorem new_pairs {ι : Type*} (D : Finset ι) (family : ι → Finset Point)
    (p z : Point) (m : Point → ℝ) (hm : ∀ w, 0 ≤ m w) (t : List Point)
    (hc : ∀ w ∈ t, col p z w → ∃ j ∈ D, z ∈ family j ∧ w ∈ family j) :
    m z * partners p z m t ≤ ∑ j ∈ D, indicator (family j) m z *
      (t.map (indicator (family j) m)).sum := by
  classical
  induction t with
  | nil => simp [partners]
  | cons w t ih =>
    have ht := ih (fun q hq => hc q (by simp [hq]))
    have hw : m z * (if col p z w then m w else 0) ≤
        ∑ j ∈ D, indicator (family j) m z * indicator (family j) m w := by
      have hn (j : ι) (a : Point) : 0 ≤ indicator (family j) m a := by
        unfold indicator; split_ifs <;> first | exact hm a | exact le_rfl
      by_cases h : col p z w
      · obtain ⟨j,hj,hz,hw⟩ := hc w (by simp) h
        rw [ite_eq_left h]
        simpa [indicator,hz,hw] using
          (single_le_sum (f := fun i => indicator (family i) m z * indicator (family i) m w)
            (fun i _ => mul_nonneg (hn i z) (hn i w)) hj)
      · simp only [ite_eq_right h,mul_zero]
        exact sum_nonneg (fun i _ => mul_nonneg (hn i z) (hn i w))
    simp only [partners,List.map_cons,List.sum_cons,mul_add,sum_add_distrib] at ht ⊢
    exact add_le_add hw ht

private theorem list_bound {ι : Type*} (D : Finset ι) (family : ι → Finset Point)
    (p : Point) (m : Point → ℝ) (hm : ∀ w, 0 ≤ m w) (t : List Point) (hn : t.Nodup)
    (hc : ∀ z ∈ t, ∀ w ∈ t, z ≠ w → col p z w → ∃ j ∈ D, z ∈ family j ∧ w ∈ family j) :
    2*pairMass p m t ≤ ∑ j ∈ D, ((t.map (indicator (family j) m)).sum)^2 := by
  classical
  induction t with
  | nil => simp [pairMass]
  | cons z t ih =>
    have ht := ih hn.of_cons (fun a ha b hb => hc a (by simp [ha]) b (by simp [hb]))
    have hp := new_pairs D family p z m hm t (fun w hw => hc z (by simp) w (by simp [hw])
      (fun he => (List.nodup_cons.mp hn).1 (he ▸ hw)))
    have hsplit (j : ι) :
        (((z::t).map (indicator (family j) m)).sum)^2 =
          2*(indicator (family j) m z*(t.map (indicator (family j) m)).sum) +
            ((t.map (indicator (family j) m)).sum)^2 + (indicator (family j) m z)^2 := by
      simp only [List.map_cons,List.sum_cons]; ring
    simp_rw [hsplit,sum_add_distrib,← mul_sum]
    rw [pairMass]
    linarith [sum_nonneg (s := D) (fun j _ => sq_nonneg (indicator (family j) m z))]

theorem pair_mass_le {ι : Type*} (D : Finset ι) (family : ι → Finset Point)
    (p : Point) (m : Point → ℝ) (hm : ∀ w, 0 ≤ m w) (t : List Point) (hn : t.Nodup)
    (hc : ∀ z ∈ t, ∀ w ∈ t, z ≠ w → col p z w → ∃ j ∈ D, z ∈ family j ∧ w ∈ family j) :
    pairMass p m t ≤ (∑ j ∈ D, (∑ z ∈ family j, m z)^2)/2 := by
  classical
  have hl := list_bound D family p m hm t hn hc
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2
  rw [mul_comm]
  apply hl.trans (sum_le_sum (fun j _ => ?_))
  have hnon : 0 ≤ (t.map (indicator (family j) m)).sum := by
    apply List.sum_nonneg
    intro a ha
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp ha
    unfold indicator; split_ifs <;> first | exact hm w | exact le_rfl
  apply pow_le_pow_left₀ hnon _ 2
  rw [← List.sum_toFinset _ hn]
  change (∑ z ∈ t.toFinset, if z ∈ family j then m z else 0) ≤ _
  rw [←sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun z hz => (mem_filter.mp hz).2) (fun z _ _ => hm z)

end Wavefront.PairFamilyBound
end Radial1505

/- ActualPairRisk -/
namespace Radial1505
/-! Uniform comparison of the ordered earlier-pair mass on the radial
board with the continuum angular integral. -/
namespace Wavefront.ActualPairRisk
open JointScan JointScan.Paper GridDirectionCover GridDirectionalRisk GridProfile
  SweepApplication ProfileCap PairFamilyBound Finset Filter
open scoped Topology

theorem weight_orient (k : ℕ) (s : Bool) (z : Point) :
    weight k (orient s z) = weight k z := by
  cases s
  · rfl
  · by_cases h : z ∈ board (6*k)
    · have h' : z.1 < 6*k ∧ z.2 < 6*k := by simpa [board] using h
      simp [weight,orient,h'.1,h'.2,NoThreeInLineWavefront.siteMass,
        NoThreeInLineWavefront.pattern_symmetric (NoThreeInLineWavefront.cell ⟨z.2,h'.2⟩)
          (NoThreeInLineWavefront.cell ⟨z.1,h'.1⟩)]
    · have h' : ¬(z.1 < 6*k ∧ z.2 < 6*k) := by simpa [board] using h
      simp [orient,weight,h',and_comm]

private theorem flat_bound {k : ℕ} (hk : 0 < k) (p : Point) :
    (∑ z ∈ flat k p none, weight k z)^2 ≤ 4 := by
  classical
  let w : Point := (p.1+1,p.2)
  have hline : flat k p none = (board (6*k)).filter (col p w) := by
    ext z
    simp [flat,w,col,sub_eq_zero]
  have hh : p ≠ w := fun he => by have h := congrArg Prod.fst he; dsimp [w] at h; omega
  have h := all_line_mass k hk p w hh
  change (∑ z ∈ (board (6*k)).filter (col p w), weight k z) < _ at h
  rw [← hline] at h
  have hnon := sum_nonneg (s := flat k p none) (fun z _ => weight_nonneg k z)
  nlinarith [mul_self_le_mul_self hnon (show (∑ z ∈ flat k p none, weight k z) ≤ 2 by linarith)]

private theorem family_sum (k : ℕ) (p : Point) (s : Bool) (j : Dir) :
    (∑ z ∈ family k p (s,j), weight k z) = ∑ z ∈ flat k (orient s p) j, weight k z := by
  unfold family
  rw [sum_image (by intro a _ b _ he; simpa using congrArg (orient s) he)]
  exact sum_congr rfl fun a _ => weight_orient k s a

private theorem orientation_sum {k : ℕ} (hk : 0 < k) (p : Point) (s : Bool) :
    (∑ j ∈ indices (6*k), (∑ z ∈ family k p (s,j), weight k z)^2) ≤ 4+squares k (orient s p) := by
  classical
  simp_rw [family_sum]
  rw [indices,sum_insert (by simp),sum_image (fun _ _ _ _ => Option.some.inj),sum_sigma]
  exact add_le_add_left (flat_bound hk _) _

noncomputable def offset : ℝ :=
  (8 + 2*GridDirectionalRisk.error+scale^2*(2*(2*UniformDirections.C+UniformDirections.K)))/2

theorem earlier_pairs_le {k : ℕ} (hk : 0 < k) {p : Point} (hp : p ∈ board (6*k))
    (l : List Point) (hn : l.Nodup) (he : ∀ z ∈ l, Early (6*k) p z) :
    pairMass p (weight k) l ≤
      (3*scale^2/Real.pi^2)*energy (mid (6*k) p.1) (mid (6*k) p.2)*
        Real.log (6*(k:ℝ)) + offset := by
  have h := pair_mass_le (univ ×ˢ indices (6*k)) (family k p) p (weight k) (weight_nonneg k) l hn
    (fun z hz w hw _ hc => covers hp (he z hz) (he w hw) hc)
  rw [sum_product,Fintype.sum_bool] at h
  have h₀ := orientation_sum hk p false
  have h₁ := orientation_sum hk p true
  have ha := squares_two_axes hk hp
  change _ ≤ 4+squares k p at h₀
  change _ ≤ 4+squares k p.swap at h₁
  calc
    _ ≤ _ := h
    _ ≤ ((4+squares k p.swap)+(4+squares k p))/2 :=
      div_le_div_of_nonneg_right (add_le_add h₁ h₀) (by norm_num)
    _ = (8+(squares k p+squares k p.swap))/2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (add_le_add_right ha 8) (by norm_num)
    _ = _ := by unfold offset; ring

theorem radial_prefix {n : ℕ} {p : Point} {l tail : List Point}
    (hl : radialOrder n = l ++ p::tail) :
    l.Nodup ∧ ∀ z ∈ l, Early n p z := by
  have hn := radialOrder_nodup n
  have ho := radialOrder_sorted n
  rw [hl,List.nodup_append] at hn
  rw [hl,List.pairwise_append] at ho
  refine ⟨hn.1,fun z hz => ⟨?_,?_,ho.2.2 z hz p (by simp)⟩⟩
  · exact hn.2.2 z hz p (by simp)
  · have hh : z ∈ radialOrder n := by rw [hl]; simp [hz]
    simpa [board] using (mem_radialOrder n z).1 hh

private theorem mid_mem {n i : ℕ} (hi : i < n) : mid n i ∈ Set.Icc 0 1 := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
  exact ⟨by unfold mid; positivity,(div_le_iff₀ hn).2 (by linarith)⟩

theorem eventually_risk
    (certificate : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, energy x y ≤ 328014/100000) :
    ∀ᶠ k : ℕ in atTop, ∀ (p : Point) (l tail : List Point), radialOrder (6*k) = l++p::tail →
      pairMass p (weight k) l ≤ (1-2*margin)*Real.log (6*(k:ℝ)) := by
  let slack := (1-2*margin) - 3*scale^2*(328014/100000)/Real.pi^2
  have hslack : 0 < slack := sub_pos.mpr angular_margin
  have hside := tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<6)
  have hlog := Real.tendsto_log_atTop.comp hside
  filter_upwards [eventually_gt_atTop 0,(tendsto_atTop.1 hlog (max 0 (offset/slack)))] with k hk hlog'
  intro p l tail hl
  have hmem : p ∈ radialOrder (6*k) := by rw [hl]; simp
  have hp := (mem_radialOrder (6*k) p).1 hmem
  obtain ⟨hn,he⟩ := radial_prefix hl
  have h := earlier_pairs_le hk (by simpa [board] using hp) l hn he
  change max 0 (offset/slack) ≤ Real.log (6*(k:ℝ)) at hlog'
  have ho := (div_le_iff₀ hslack).1 ((le_max_right ..).trans hlog')
  have ha := certificate _ (mid_mem hp.1) _ (mid_mem hp.2)
  have hc : 0 ≤ (3*scale^2/Real.pi^2)*Real.log (6*(k:ℝ)) :=
    mul_nonneg (by positivity) ((le_max_left ..).trans hlog')
  have hb := mul_le_mul_of_nonneg_right ha hc
  dsimp only [slack] at ho
  calc
    _ ≤ _ := h
    _ = _ := by rw [mul_right_comm (3*scale^2/Real.pi^2),mul_comm _ (energy ..)]
    _ ≤ _ := add_le_add hb ho
    _ = _ := by ring

end Wavefront.ActualPairRisk
end Radial1505
