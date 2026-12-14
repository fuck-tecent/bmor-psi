import Conjectures.NoThreeInLine.Density1505AllLargeN.IntegerScores
import Conjectures.NoThreeInLine.Density1505AllLargeN.Geometry

/- Adapted and reorganized from cptdavijones, DensityGain, Apache 2.0,
Goldbach proofs revision 3f9c8ada1527e3ae6819831fde38412dd94bef5d.
Thomas Prellberg, arXiv 2612.12629v1. This variant uses a sharper angular
certificate, a different scale, adjusted point bounds and new extraction. -/

/- BoardBoxes -/
namespace Radial1505
/-! Dyadic boxes remain inside a single matrix cell along each coordinate,
including after reflection and transposition. -/
namespace Wavefront.BoardBoxes
open IntegerRay

def alignedCoord (D k : ℕ) : Prop :=
  k+D ≤ M ∧ ∀ flip : Bool,
    let c := reflect flip k D
    c+D ≤ M ∧ c+D ≤ (c/Q+1)*Q

def aligned (B : IntegerRay.Box) : Prop :=
  0 < B.width ∧ alignedCoord B.width B.x ∧ alignedCoord B.width B.y

def holds (B : IntegerRay.Box) (x y : ℝ) : Prop :=
  (B.x : ℝ) ≤ (M:ℝ)*x ∧ (M:ℝ)*x ≤ B.x+(B.width:ℝ) ∧
  (B.y : ℝ) ≤ (M:ℝ)*y ∧ (M:ℝ)*y ≤ B.y+(B.width:ℝ)

private theorem aligned_dyadic (l i : ℕ) (hl : l ≤ 11)
    (hi : i < 6*2^l) :
    alignedCoord (2^(15-l)) (i*(2^(15-l))) := by
  unfold alignedCoord
  constructor
  · interval_cases l <;> norm_num [M,Q] at * <;> omega
  · intro flip
    cases flip <;> interval_cases l <;> norm_num [reflect,M,Q] at * <;> omega

theorem aligned_integerBox (b : BoxCover.Box) (hb : BoxCover.onBoard b) (hl : b.level ≤ 11) :
    aligned (BoxCover.integerBox b) := by
  exact ⟨by dsimp [BoxCover.integerBox, BoxCover.integerWidth]; positivity,
    aligned_dyadic _ _ hl hb.1, aligned_dyadic _ _ hl hb.2⟩

theorem aligned_transpose {B : IntegerRay.Box} (hb : aligned B) (axis : Fin 2) :
    aligned (transpose B axis) := by
  unfold transpose
  split_ifs
  · exact hb
  · exact ⟨hb.1,hb.2.2,hb.2.1⟩

theorem reflected_holds {k d : ℕ} (h : k+d ≤ M) {x : ℝ}
    (hx : k ≤ (M:ℝ)*x) (hx' : (M:ℝ)*x ≤ k+(d:ℝ)) (r : Bool) :
    (reflect r k d:ℝ) ≤ M*RayGeometry.reflCoord r x ∧
    (M:ℝ)*RayGeometry.reflCoord r x ≤ reflect r k d+(d:ℝ) := by
  cases r
  · exact ⟨hx,hx'⟩
  · simp only [reflect,RayGeometry.reflCoord,ite_true,Nat.cast_sub h,Nat.cast_add]
    constructor <;> linarith

end Wavefront.BoardBoxes
end Radial1505

/- ChordBridge -/
namespace Radial1505
/-! The two reflected rays constitute the entire angular profile used
in the ordered sweep. The bridge keeps the four axis/sign choices and
the truncation of the chord numerator as in Prellberg, Appendix A. -/
namespace Wavefront.ChordBridge
open Slices RayGeometry ProfileCap Angular MeasureTheory Set

noncomputable def rayIntegralAt (r s : Bool) (x y m : ℝ) :=
  ∫ t in (0:ℝ)..1, rayValue r s (reflCoord r x) (reflCoord s y) m t

private theorem right_value (neg : Bool) (x y m t : ℝ) :
    rayValue false neg (reflCoord false x) (reflCoord neg y) m t =
      field (x+t) y t (radiusSq x y) (signedSlope neg m) := by
  cases neg <;> simp [rayValue,reflCoord,rootRadius,RayGeometry.slope,signedSlope,radiusSq]

private theorem left_value (neg : Bool) (x y m t : ℝ) :
    rayValue true (!neg) (reflCoord true x) (reflCoord (!neg) y) m t =
      field (x+(-t)) y (-t) (radiusSq x y) (signedSlope neg m) := by
  cases neg <;> simp [rayValue,reflCoord,rootRadius,RayGeometry.slope,signedSlope,radiusSq,
    field_eq_density] <;> ring_nf

theorem profile_eq_rays (x y m : ℝ) (neg : Bool) :
    profile x y (radiusSq x y) (signedSlope neg m) =
      rayIntegralAt false neg x y m + rayIntegralAt true (!neg) x y m := by
  let g (t : ℝ) := field (x+t) y t (radiusSq x y) (signedSlope neg m)
  have hg : IntervalIntegrable g volume (-1) 1 := field_interval_integrable ..
  have hl : IntervalIntegrable g volume (-1) 0 :=
    hg.mono_set (by rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
                    exact Icc_subset_Icc le_rfl (by norm_num))
  have hr : IntervalIntegrable g volume 0 1 :=
    hg.mono_set (by rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
                    exact Icc_subset_Icc (by norm_num) le_rfl)
  change (∫ t in (-1:ℝ)..1, g t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hl hr, add_comm]
  unfold rayIntegralAt
  simp_rw [right_value, left_value]
  change _ = (∫ t in (0:ℝ)..1, g t) + ∫ t in (0:ℝ)..1, g (-t)
  rw [intervalIntegral.integral_comp_neg]
  simp

def chart (axis : Fin 2) (x y : ℝ) : ℝ × ℝ :=
  if axis = 0 then (x,y) else (y,x)

theorem axis_eq_chart (axis : Fin 2) (x y u : ℝ) :
    axisProfile x y axis u = profile (chart axis x y).1 (chart axis x y).2
      (radiusSq (chart axis x y).1 (chart axis x y).2) u := by
  unfold axisProfile chart
  split_ifs
  · rfl
  · simp [radiusSq, add_comm]

/-- Pointwise implication from the two individual ray majorants to the
nonnegative integer numerator, including the cap by the board width. -/
theorem profile_le_bin (B : IntegerRay.Box) (N a : ℕ) (axis : Fin 2) (neg : Bool)
    (x y m : ℝ)
    (hr : let p := chart axis x y
          10 * (IntegerRay.M : ℝ) * rayIntegralAt false neg p.1 p.2 m ≤
            (IntegerRay.ray (IntegerRay.transpose B axis) N a false neg : ℝ))
    (hl : let p := chart axis x y
          10 * (IntegerRay.M : ℝ) * rayIntegralAt true (!neg) p.1 p.2 m ≤
            (IntegerRay.ray (IntegerRay.transpose B axis) N a true (!neg) : ℝ)) :
    0 ≤ axisProfile x y axis (signedSlope neg m) ∧
      axisProfile x y axis (signedSlope neg m) ≤
        (IntegerRay.binBound B N axis neg a : ℝ)/(10*(IntegerRay.M:ℝ)) := by
  let p := chart axis x y
  rw [axis_eq_chart]
  change 0 ≤ profile p.1 p.2 _ _ ∧ profile p.1 p.2 _ _ ≤ _
  obtain ⟨h0,hcap⟩ := chord_cap p.1 p.2 (radiusSq p.1 p.2) (signedSlope neg m)
  refine ⟨h0,(le_div_iff₀ (by norm_num [IntegerRay.M,IntegerRay.Q])).2 ?_⟩
  let f := profile p.1 p.2 (radiusSq p.1 p.2) (signedSlope neg m)
  let M := (IntegerRay.M:ℝ)
  have hM : 0 ≤ M := by positivity
  have hcap' : f*(10*M) ≤ (31:ℝ)*M := by
    change f ≤ 31/10 at hcap
    nlinarith [mul_le_mul_of_nonneg_right hcap hM]
  have hsum : f*(10*M) ≤
      ((IntegerRay.ray (IntegerRay.transpose B axis) N a false neg +
        IntegerRay.ray (IntegerRay.transpose B axis) N a true (!neg):ℤ):ℝ) := by
    dsimp only [p] at *
    change profile _ _ _ _ * (10*M) ≤ _
    rw [profile_eq_rays,Int.cast_add,add_mul]
    change 10*M*_ ≤ _ at hr hl
    linarith
  have habs : (IntegerRay.chord B N a axis neg : ℝ) ≤
      (IntegerRay.binBound B N axis neg a : ℝ) := by
    unfold IntegerRay.binBound
    rw [← Int.cast_natCast (R := ℝ)]
    exact Int.cast_le.mpr (Int.le_natAbs (a := IntegerRay.chord B N a axis neg))
  apply le_trans _ habs
  unfold IntegerRay.chord
  rw [Int.cast_min,le_min_iff]
  exact ⟨by simpa [M] using hcap',hsum⟩

end Wavefront.ChordBridge
end Radial1505

/- JumpScale -/
namespace Radial1505
/-! Equality of the normalized, signed strip integral bound with the
truncated integer computation of Prellberg, arXiv:2612.12629v1, Appendix A. -/

namespace Wavefront.JumpScale

open Finset IntegerRay RayGeometry

def jump (r s : Bool) (i J j : ℕ) : ℤ :=
  (cellHeight r s i j : ℤ) - ((if j = J then 0 else cellHeight r s i (j-1) : ℕ) : ℤ)

def cutAt (x y d N a startX : ℕ) (r s : Bool) (i j : ℕ) : ℕ :=
  crossing x y d N a j (max startX (i*Q)) (jump r s i (y/Q) j)

def clipWidth (i startX q : ℕ) : ℕ :=
  let R := (i+1)*Q
  R - min R (max (max startX (i*Q)) q)

def stripIntTerm (x y d N a startX : ℕ) (r s : Bool) (i j : ℕ) : ℤ :=
  jump r s i (y/Q) j * (clipWidth i startX (cutAt x y d N a startX r s i j) : ℤ)

private theorem row_value (r s : Bool) (i : Fin 6) (J j : ℕ) :
    rowHeight r s i J j = if J ≤ j then (cellHeight r s i.val j : ℝ) else 0 := by
  by_cases hj : j < 6
  · have hh := cellHeight_eq_pattern r s i ⟨j,hj⟩
    change cellHeight r s i.val j = _ at hh
    by_cases hJ : J ≤ j <;> cases r <;> cases s <;> simp [rowHeight, hj, hJ, hh, orient, Fin.revPerm]
  · simp [rowHeight, hj, cellHeight]

theorem row_delta_eq_zero (r s : Bool) (i : Fin 6) (J j : ℕ) (h : j < J) :
    rowHeight r s i J j - previous (rowHeight r s i J) j = 0 := by
  cases j with
  | zero => simp [previous, row_value, show ¬ J ≤ 0 by omega]
  | succ j => simp [previous, row_value, show ¬ J ≤ j+1 by omega, show ¬ J ≤ j by omega]

theorem row_delta_eq (r s : Bool) (i : Fin 6) (J j : ℕ) (h : J ≤ j) :
    rowHeight r s i J j - previous (rowHeight r s i J) j = (jump r s i.val J j : ℝ) := by
  cases j with
  | zero => have hJ : J = 0 := by omega
            simp [hJ, row_value, previous, jump]
  | succ j =>
    by_cases hj : j+1 = J
    · simp [row_value, previous, jump, hj, show ¬J ≤ j by omega]
    · simp [row_value, previous, jump, h, hj, show J ≤ j by omega]

private theorem scaled_width (U q i : ℕ) :
    (M:ℝ) * Ray.remainingWidth (max ((U:ℝ)/M) ((i:ℝ)/6))
        (((i:ℝ)+1)/6) ((q:ℝ)/M) = (clipWidth i U q : ℝ) := by
  have hr : 0 < (M:ℝ) := by norm_num [M,Q]
  have hedge (k : ℕ) : (k:ℝ)/6 = ((k*Q:ℕ):ℝ)/M := by
    simp only [Nat.cast_mul]
    norm_num [M,Q]
    ring
  have hrEdge : ((i:ℝ)+1)/6 = (((i+1)*Q : ℕ):ℝ)/M := by
    simpa only [Nat.cast_add, Nat.cast_one] using hedge (i+1)
  rw [hrEdge, hedge i]
  unfold Ray.remainingWidth clipWidth
  simp only [max_div_div_right hr.le, min_div_div_right hr.le, ← sub_div,
    Nat.cast_sub (min_le_left _ _), Nat.cast_min, Nat.cast_max]
  field_simp

private theorem cast_rangeSum (f : ℕ → ℤ) (lo len : ℕ) :
    ((rangeSum f lo len : ℤ) : ℝ) = rangeSum (fun j => (f j : ℝ)) lo len := by
  induction len with
  | zero => simp [rangeSum]
  | succ k ih => simp [rangeSum,ih]

private theorem trim {A : Type*} [AddCommMonoid A] (f g : ℕ → A) (lo n : ℕ)
    (h0 : ∀ j < lo, f j = 0) (h1 : ∀ j, lo ≤ j → f j = g j) :
    (∑ j ∈ range n, f j) = rangeSum g lo (n-lo) := by
  induction n with
  | zero => simp [rangeSum]
  | succ n ih =>
    rw [sum_range_succ, ih]
    by_cases hn : n < lo
    · rw [h0 n hn, add_zero, show n+1-lo = n-lo by omega]
    · rw [show n+1-lo = (n-lo)+1 by omega, rangeSum,
        show lo + (n-lo) = n by omega, h1 n (by omega)]

private theorem scaled_strip (x y d N a U : ℕ) (r s : Bool) (i : Fin 6) :
    (M:ℝ) * (∑ j ∈ range 7,
      (rowHeight r s i (y/Q) j - previous (rowHeight r s i (y/Q)) j) *
      Ray.remainingWidth (max ((U:ℝ)/M) ((i:ℝ)/6)) (((i:ℝ)+1)/6)
        ((cutAt x y d N a U r s i.val j : ℝ)/M)) =
      (strip x y d N a U r s i.val : ℝ) := by
  change _ = ((rangeSum (stripIntTerm x y d N a U r s i.val) (y/Q) (7-y/Q) : ℤ) : ℝ)
  rw [Finset.mul_sum, cast_rangeSum]
  apply trim
  · intro j hj
    rw [row_delta_eq_zero _ _ _ _ _ hj, zero_mul, mul_zero]
  · intro j hj
    rw [row_delta_eq _ _ _ _ _ hj, mul_left_comm, scaled_width]
    simp [stripIntTerm]

private theorem strip_zero (x y d N a U : ℕ) (r s : Bool) (i : ℕ) (hi : i < U/Q) :
    strip x y d N a U r s i = 0 := by
  have hR : (i+1)*Q ≤ U := (Nat.le_div_iff_mul_le (by decide : 0 < Q)).mp hi
  change rangeSum (stripIntTerm x y d N a U r s i) (y/Q) (7-y/Q) = 0
  rw [rangeSum_eq]
  apply sum_eq_zero
  intro j _
  have hz (q : ℕ) : clipWidth i U q = 0 := by
    dsimp only [clipWidth]
    rw [min_eq_left (hR.trans ((le_max_left U _).trans (le_max_left _ q))), Nat.sub_self]
  simp only [stripIntTerm, hz, Nat.cast_zero, mul_zero]

def integerStart (B : IntegerRay.Box) (N a : ℕ) (r s : Bool) : ℕ :=
  start (reflect r B.x B.width) (reflect s B.y B.width) B.width N a r s

noncomputable def integerCut (B : IntegerRay.Box) (N a : ℕ) (r s : Bool)
    (i : Fin 6) (j : ℕ) : ℝ :=
  (cutAt (reflect r B.x B.width) (reflect s B.y B.width) B.width N a
    (integerStart B N a r s) r s i.val j : ℝ)/M

/-- No geometric hypotheses are needed for this identity: it matches the
signed real sum, the omitted zero prefixes, and the integer scale exactly. -/
theorem jumpUpper_eq_ray (B : IntegerRay.Box) (N a : ℕ) (r s : Bool) :
    (M:ℝ) * jumpUpper r s ((integerStart B N a r s : ℝ)/M)
      ((reflect s B.y B.width)/Q) (integerCut B N a r s) = (ray B N a r s : ℝ) := by
  let x := reflect r B.x B.width
  let y := reflect s B.y B.width
  let U := integerStart B N a r s
  let f (i : ℕ) := strip x y B.width N a U r s i
  have hs : (M:ℝ) * jumpUpper r s ((U:ℝ)/M) (y/Q) (integerCut B N a r s) =
      ∑ i : Fin 6, (f i.val : ℝ) := by
    rw [jumpUpper, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    exact scaled_strip x y B.width N a U r s i
  rw [hs, Fin.sum_univ_eq_sum_range (fun i => (f i : ℝ)) 6]
  change _ = ((rangeSum f (U/Q) (6-U/Q) : ℤ) : ℝ)
  rw [cast_rangeSum]
  exact trim _ _ (U/Q) 6 (fun j hj => by simp [f, strip_zero _ _ _ _ _ _ _ _ _ hj])
    (fun _ _ => rfl)

end Wavefront.JumpScale
end Radial1505

/- RoundRay -/
namespace Radial1505
/-! Comparison of the integer floor and ceiling operations in the Appendix A
ray verifier with the actual geometric crossings. All lengths in this module
are expressed in units of one integer coordinate of the dilated board. -/
namespace Wavefront.Rounding
open Wavefront.IntegerRay

private theorem toNat_real (w : ℤ) : (w.toNat : ℝ) = max 0 (w:ℝ) := by
  by_cases h : 0 ≤ w
  · have h' : (0:ℝ) ≤ w := by exact_mod_cast h
    rw [max_eq_right h']
    exact_mod_cast Int.toNat_of_nonneg h
  · have h' : (w:ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge h
    rw [max_eq_left h', Int.toNat_of_nonpos (le_of_not_ge h)]
    simp

theorem start_le_exit
    {X Y d N a : ℕ} (r s : Bool) {x y m : ℝ} (hN : 0 < N)
    (hyM : Y+d ≤ M)
    (hx : (X:ℝ) ≤ x) (hxd : x ≤ X+(d:ℝ)) (hyd : y ≤ Y+(d:ℝ))
    (hmlo : a/(N:ℝ) ≤ m) (hmhi : m ≤ ((a:ℝ)+1)/N) :
    (start X Y d N a r s : ℝ) ≤ x + Ray.entry x y (corner r) (corner s) m := by
  let w : ℤ := N*((corner r:ℤ)-X-d) + ((if s then a+1 else a : ℕ):ℤ)*((corner s:ℤ)-Y-d)
  let A : ℝ := ((corner r:ℝ)-x) + m*((corner s:ℝ)-y)
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hm : 0 ≤ m := (by positivity : 0 ≤ (a:ℝ)/N).trans hmlo
  have hlow := (div_le_iff₀ hNr).mp hmlo
  have hhigh := (le_div_iff₀ hNr).mp hmhi
  have hY : (Y:ℝ)+d ≤ M := by exact_mod_cast hyM
  have hside : ((if s then a+1 else a : ℕ):ℝ)*((corner s:ℝ)-Y-d) ≤
      m*N*((corner s:ℝ)-Y-d) := by
    cases s with
    | false =>
      simp only [Bool.false_eq_true,ite_false,corner]
      exact mul_le_mul_of_nonneg_right hlow (by linarith)
    | true =>
      simp only [ite_true,corner,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
      exact mul_le_mul_of_nonpos_right hhigh (by linarith [Nat.cast_nonneg Y (α := ℝ), Nat.cast_nonneg d (α := ℝ)])
  have hw : (w:ℝ) ≤ (N:ℝ)*A := by
    dsimp [w,A]
    push_cast
    have h₁ := mul_le_mul_of_nonneg_left hxd hNr.le
    have h₂ := mul_le_mul_of_nonneg_left hyd (mul_nonneg hm hNr.le)
    push_cast at hside
    linarith
  have hmax : (w.toNat:ℝ) ≤ (N:ℝ)*max 0 A := by
    rw [toNat_real]
    exact max_le (by positivity) (hw.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hNr.le))
  have hden : (N:ℝ)^2*(1+m^2) ≤ (N:ℝ)^2+((a:ℝ)+1)^2 := by
    nlinarith [pow_le_pow_left₀ (mul_nonneg hm hNr.le) hhigh 2]
  have hfloor :
      ((2*N*w.toNat/(N*N+(a+1)^2) : ℕ):ℝ) ≤
      2*(N:ℝ)*w.toNat/((N:ℝ)^2+((a:ℝ)+1)^2) := by
    convert (Nat.cast_div_le (α := ℝ) (m := 2*N*w.toNat) (n := N*N+(a+1)^2)) using 1
    push_cast
    ring
  change ((X+(2*N*w.toNat)/(N*N+(a+1)^2):ℕ):ℝ) ≤ _
  rw [Nat.cast_add]
  apply add_le_add hx
  apply hfloor.trans
  calc
    _ ≤ 2*(N:ℝ)*((N:ℝ)*max 0 A)/((N:ℝ)^2*(1+m^2)) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hmax (by positivity)) (by positivity) hden
    _ = _ := by
      change _ = 2*max 0 A/(1+m^2)
      field_simp

private theorem ceiling_nat {n a : ℕ} (ha : 0 < a) :
    (n:ℝ)/a ≤ (((n+a-1)/a : ℕ):ℝ) := by
  apply (div_le_iff₀ (by exact_mod_cast ha : (0:ℝ) < a)).2
  have hr := Nat.mod_lt (n+a-1) ha
  have hq := Nat.mod_add_div (n+a-1) a
  have h : n ≤ a * ((n+a-1)/a) := by omega
  rw [mul_comm]
  exact_mod_cast h

theorem crossing_le {X Y d N a j L : ℕ} {jump : ℤ} {x y m : ℝ}
    (hj : j ≠ Y/Q) (hjump : 0 < jump) (he : Y+d ≤ j*Q) (_hN : 0 < N)
    (hx : (X:ℝ) ≤ x) (hy : y ≤ Y+(d:ℝ)) (hm : 0 < m)
    (hhi : m ≤ ((a:ℝ)+1)/N) :
    (crossing X Y d N a j L jump : ℝ) ≤ x + ((j*Q:ℕ)-y)/m := by
  simp only [crossing,ite_eq_right hj,ite_eq_left hjump,Nat.cast_add]
  have hh : (Y+d:ℕ) ≤ j*Q := he
  trans (X:ℝ) + (((j*Q:ℕ):ℝ)-((Y:ℝ)+d))/(((a:ℝ)+1)/N)
  · apply add_le_add le_rfl
    apply (Nat.cast_div_le (α := ℝ)).trans_eq
    rw [Nat.cast_mul, Nat.cast_sub hh, Nat.cast_add, Nat.cast_add, Nat.cast_one, div_div_eq_mul_div]
    ring
  · apply Ray.crossing_lower (X:ℝ) (Y:ℝ) (d:ℝ) x y (j*Q:ℕ) m _ hx hy _ hm hhi
    exact_mod_cast he

theorem crossing_ge {X Y d N a j L : ℕ} {jump : ℤ} {x y m : ℝ}
    (hj : j ≠ Y/Q) (hjump : jump ≤ 0) (he : Y ≤ j*Q) (ha : 0 < a) (hN : 0 < N)
    (hx : x ≤ X+(d:ℝ)) (hy : (Y:ℝ) ≤ y) (hy' : y ≤ (j*Q:ℕ))
    (hlo : (a:ℝ)/N ≤ m) :
    x + ((j*Q:ℕ)-y)/m ≤ (crossing X Y d N a j L jump : ℝ) := by
  simp only [crossing,ite_eq_right hj,ite_eq_right (not_lt.mpr hjump),ite_eq_right ha.ne',Nat.cast_add]
  trans (X:ℝ)+d + (((j*Q:ℕ):ℝ)-(Y:ℝ))/((a:ℝ)/N)
  · exact Ray.crossing_upper _ _ _ _ _ _ _ _ hx hy hy' (by positivity) hlo
  · apply add_le_add le_rfl
    apply le_trans _ (ceiling_nat (n := N*(j*Q-Y)) ha)
    simp only [div_div_eq_mul_div, Nat.cast_mul, Nat.cast_sub he]
    ring_nf
    exact le_rfl

/-- In the first slope bin an infinite upper crossing is represented by the
board edge. After clipping to a strip ending before that edge it is sufficient. -/
theorem crossing_zero_bin_clipped {X Y d N j L R : ℕ} {jump : ℤ} (q : ℝ)
    (hj : j ≠ Y/Q) (hjump : jump ≤ 0) (hR : R ≤ M) :
    min (R:ℝ) (max (L:ℝ) q) ≤ (crossing X Y d N 0 j L jump : ℝ) := by
  simp only [crossing,ite_eq_right hj,ite_eq_right (not_lt.mpr hjump),ite_true]
  exact (min_le_left _ _).trans (by exact_mod_cast hR)

end Wavefront.Rounding
end Radial1505

/- RayScaledCrossings -/
namespace Radial1505
/-! Unit-coordinate versions of the integer crossing bounds for the
positive ray. -/

open Wavefront.IntegerRay
namespace Wavefront.RayGeometry

theorem Mpos : (0 : ℝ) < M := by norm_num [IntegerRay.M, Q]

theorem tick_dilate (j : ℕ) : ((j*Q : ℕ):ℝ) = M*((j:ℝ)/6) := by
  rw [Nat.cast_mul]
  norm_num [IntegerRay.M, Q]
  ring

private theorem corner_dilate (r : Bool) : (IntegerRay.corner r : ℝ) = M*corner r := by
  cases r <;> simp [IntegerRay.corner, corner]

theorem entry_dilate (r s : Bool) (x y m : ℝ) :
    Ray.entry (M*x) (M*y) (IntegerRay.corner r) (IntegerRay.corner s) m =
      M*Ray.entry x y (corner r) (corner s) m := by
  rw [corner_dilate,corner_dilate]
  unfold Ray.entry
  set A := corner r - x + m*(corner s - y)
  have eq : (M*(corner r) - M*x) + m*(M*(corner s) - M*y) = M*A := by dsimp [A]; ring
  rw [eq, show max (0:ℝ) (M*A) = M*max 0 A by
    rw [mul_max_of_nonneg _ _ Mpos.le, mul_zero]]
  ring

theorem start_unit {X Y d N a : ℕ} (r s : Bool) {x y m : ℝ} (hN : 0 < N)
    (hboard : Y+d ≤ M) (hx : (X:ℝ) ≤ M*x) (hxd : (M:ℝ)*x ≤ X+d)
    (hyd : (M:ℝ)*y ≤ Y+d) (hl : (a:ℝ)/N ≤ m) (hh : m ≤ ((a:ℝ)+1)/N) :
    (start X Y d N a r s : ℝ)/M ≤ x + Ray.entry x y (corner r) (corner s) m := by
  have h := Rounding.start_le_exit r s hN hboard hx hxd hyd hl hh
  rw [entry_dilate] at h
  apply (div_le_iff₀ Mpos).mpr
  apply h.trans_eq
  ring

theorem edge_dilate (x y m : ℝ) (j : ℕ) :
    M*x + (((j*Q:ℕ):ℝ) - M*y)/m = M*edge x y m j := by
  rw [tick_dilate]
  unfold edge
  ring

theorem first_row_le {Y : ℕ} {y : ℝ} (hy : (Y:ℝ) ≤ M*y) :
    ((Y/Q : ℕ):ℝ)/6 ≤ y := by
  have h : (((Y/Q)*Q:ℕ):ℝ) ≤ Y := by exact_mod_cast Nat.div_mul_le_self Y Q
  rw [tick_dilate] at h
  exact (le_of_mul_le_mul_left (h.trans hy) Mpos)

theorem normalized_left (startX i : ℕ) :
    ((max startX (i*Q):ℕ):ℝ)/M = max ((startX:ℝ)/M) ((i:ℝ)/6) := by
  rw [Nat.cast_max, ← max_div_div_right Mpos.le, tick_dilate, mul_div_cancel_left₀ _ Mpos.ne']

private theorem width_antitone (L R : ℝ) : Antitone (Ray.remainingWidth L R) := by
  intro a b hab
  exact sub_le_sub_left (min_le_min_left _ (max_le_max_left _ hab)) _

/-- Above the initial row, the signed crossing used by the integer algorithm
gives the correct one-sided bound on the clipped tail length, including the
first slope bin where the upper crossing uses the board edge. -/
theorem later_cut_comparison {X Y d N a j L₀ : ℕ} {jump : ℤ} {x y m L R : ℝ}
    (hN : 0 < N) (hm : 0 < m) (hJ : Y/Q < j) (hedge : Y+d ≤ j*Q)
    (hx : (X:ℝ) ≤ M*x) (hxd : (M:ℝ)*x ≤ X+d)
    (hy : (Y:ℝ) ≤ M*y) (hyd : (M:ℝ)*y ≤ Y+d)
    (hlo : (a:ℝ)/N ≤ m) (hhi : m ≤ ((a:ℝ)+1)/N) (hR : R ≤ 1) :
    (0 < jump → Ray.remainingWidth L R (edge x y m j) ≤
      Ray.remainingWidth L R ((crossing X Y d N a j L₀ jump : ℝ)/M)) ∧
    (jump < 0 → Ray.remainingWidth L R ((crossing X Y d N a j L₀ jump : ℝ)/M) ≤
      Ray.remainingWidth L R (edge x y m j)) := by
  constructor
  · intro hp
    apply width_antitone
    apply (div_le_iff₀ Mpos).mpr
    rw [mul_comm _ (M:ℝ), ← edge_dilate]
    exact Rounding.crossing_le hJ.ne' hp hedge hN hx hyd hm hhi
  · intro hn
    by_cases hz : a = 0
    · subst a
      simp only [crossing, ite_eq_right hJ.ne', ite_eq_right (not_lt.mpr hn.le), ite_true,
        div_self Mpos.ne']
      unfold Ray.remainingWidth
      have h : min R (max L 1) = R := min_eq_left (hR.trans (le_max_right _ _))
      rw [h, sub_self]
      exact sub_nonneg.mpr (min_le_left _ _)
    · apply width_antitone
      apply (le_div_iff₀ Mpos).mpr
      rw [mul_comm _ (M:ℝ), ← edge_dilate]
      have htop : (M:ℝ)*y ≤ ((j*Q:ℕ):ℝ) := hyd.trans (by exact_mod_cast hedge)
      exact Rounding.crossing_ge hJ.ne' hn.le (by omega) (Nat.pos_of_ne_zero hz) hN hxd hy htop hlo

end Wavefront.RayGeometry
end Radial1505

/- CornerGeometry -/
namespace Radial1505
/-! Affine lower starts and signed crossing times for the four-vertex
certificate, in units of one tick on the integer board. -/
namespace Wavefront.CornerGeometry
open IntegerRay RayGeometry JumpScale Finset

noncomputable def startAt (r s : Bool) (N a : ℕ) (X Y : ℝ) : ℝ :=
  X + 2*N*((N:ℝ)*((IntegerRay.corner r:ℝ)-X) +
    ((if s then a+1 else a : ℕ):ℝ)*((IntegerRay.corner s:ℝ)-Y)) /
    ((N:ℝ)^2+((a:ℝ)+1)^2)

theorem startAt_le (r s : Bool) {N a : ℕ} {X Y m : ℝ} (hn : 0 < N)
    (hy : 0 ≤ Y) (hy' : Y ≤ M) (hm : 0 ≤ m)
    (hl : (a:ℝ)/N ≤ m) (hh : m ≤ ((a:ℝ)+1)/N) :
    max X (startAt r s N a X Y) ≤ X + Ray.entry X Y (IntegerRay.corner r) (IntegerRay.corner s) m := by
  have hN : (0:ℝ) < N := by exact_mod_cast hn
  have hlo := (div_le_iff₀ hN).mp hl
  have hhi := (le_div_iff₀ hN).mp hh
  let A := (IntegerRay.corner r : ℝ)-X + m*((IntegerRay.corner s:ℝ)-Y)
  let w := (N:ℝ)*((IntegerRay.corner r:ℝ)-X) +
    ((if s then a+1 else a : ℕ):ℝ)*((IntegerRay.corner s:ℝ)-Y)
  have hside : ((if s then a+1 else a : ℕ):ℝ)*((IntegerRay.corner s:ℝ)-Y) ≤
      m*N*((IntegerRay.corner s:ℝ)-Y) := by
    cases s
    · exact mul_le_mul_of_nonneg_right hlo (sub_nonneg.mpr hy')
    · simpa only [ite_true, Nat.cast_add, Nat.cast_one] using
        mul_le_mul_of_nonpos_right hhi (show (IntegerRay.corner true:ℝ)-Y ≤ 0 by simpa [IntegerRay.corner] using hy)
  have hw : w ≤ (N:ℝ)*max 0 A := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right 0 A) hN.le)
    dsimp only [w,A]
    linarith
  have hden : (N:ℝ)^2*(1+m^2) ≤ (N:ℝ)^2+((a:ℝ)+1)^2 := by
    nlinarith [pow_le_pow_left₀ (mul_nonneg hm hN.le) hhi 2]
  unfold Ray.entry
  change max X (X + 2*N*w/_) ≤ X + 2*max 0 A/(1+m^2)
  refine max_le (le_add_of_nonneg_right (by have := le_max_left 0 A; positivity)) (add_le_add_right ?_ _)
  calc
    2*(N:ℝ)*w/((N:ℝ)^2+((a:ℝ)+1)^2) ≤ 2*N*((N:ℝ)*max 0 A)/((N:ℝ)^2*(1+m^2)) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hw (by positivity)) (by positivity) hden
    _ = _ := by field_simp

noncomputable def crossAt (N a j : ℕ) (positive : Bool) (X Y : ℝ) : ℝ :=
  if positive then X + N*((j*Q:ℕ)-Y)/((a:ℝ)+1)
  else if a=0 then M else X + N*((j*Q:ℕ)-Y)/a

private theorem crossAt_lower {N a j : ℕ} {X Y m : ℝ}
    (hn : 0 < N) (hm : 0 < m) (hh : m ≤ ((a:ℝ)+1)/N) (hy : Y ≤ (j*Q:ℕ)) :
    crossAt N a j true X Y ≤ X + ((j*Q:ℕ)-Y)/m := by
  unfold crossAt
  simp only [ite_true]
  apply add_le_add_right
  rw [div_le_div_iff₀ (by positivity) hm]
  have h := (le_div_iff₀ (by exact_mod_cast hn : (0:ℝ)<N)).1 hh
  nlinarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hy)]

private theorem crossAt_upper {N a j : ℕ} {X Y m : ℝ}
    (hn : 0 < N) (ha : 0 < a) (hm : 0 < m) (hl : (a:ℝ)/N ≤ m) (hy : Y ≤ (j*Q:ℕ)) :
    X + ((j*Q:ℕ)-Y)/m ≤ crossAt N a j false X Y := by
  simp only [crossAt, Bool.false_eq_true, ite_false, ite_eq_right ha.ne']
  apply add_le_add_right
  rw [div_le_div_iff₀ hm (by exact_mod_cast ha : (0:ℝ)<a)]
  have h := (div_le_iff₀ (by exact_mod_cast hn : (0:ℝ)<N)).1 hl
  nlinarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hy)]

/-- In the initial row the fourth branch repeats the strip width. -/
noncomputable def proxyCut (N a i J j : ℕ) (pos : Bool) (X Y : ℝ) : ℝ :=
  if j ≤ J then (i*Q:ℕ) else crossAt N a j pos X Y

noncomputable def widthAt (r s : Bool) (N a i J j : ℕ) (pos : Bool) (X Y : ℝ) : ℝ :=
  let R : ℝ := ((i+1)*Q:ℕ)
  max 0 (min Q (min (R-X) (min (R-startAt r s N a X Y) (R-proxyCut N a i J j pos X Y))))

private theorem scaled_width (r s : Bool) (N a J j i : ℕ) (pos : Bool) (X Y : ℝ) :
    M * Ray.remainingWidth
      (max (max X (startAt r s N a X Y)/(M:ℝ)) ((i:ℝ)/6))
      (((i:ℝ)+1)/6) (proxyCut N a i J j pos X Y/(M:ℝ)) =
    widthAt r s N a i J j pos X Y := by
  have hedge (k : ℕ) : (k:ℝ)/6 = ((k*Q:ℕ):ℝ)/M := by
    rw [Nat.cast_mul]; norm_num [M,Q]; ring
  have he : ((i:ℝ)+1)/6 = (((i+1)*Q:ℕ):ℝ)/M := by simpa using hedge (i+1)
  rw [he,hedge]
  unfold Ray.remainingWidth widthAt
  simp only [max_div_div_right Mpos.le,min_div_div_right Mpos.le,← sub_div,
    ← max_sub_sub_left, ← min_sub_sub_left, sub_self]
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ Mpos.ne']
  have hgap : (((i+1)*Q:ℕ):ℝ) - ((i*Q:ℕ):ℝ) = Q := by push_cast; ring
  rw [hgap]
  ac_rfl

/-- The reflected ray at an actual point is bounded by the signed sum of
the four-branch affine widths. The bin endpoints and reflected coordinates
are shared by every strip in the sum. -/
theorem ray_width_bound (r s : Bool) (x y m : ℝ) (N a J : ℕ)
    (hn : 0 < N) (hm : 0 < m) (hl : (a:ℝ)/N ≤ m) (hh : m ≤ ((a:ℝ)+1)/N)
    (hy : 0 ≤ (M:ℝ)*y) (hy' : (M:ℝ)*y ≤ M)
    (hj : (J:ℝ)/6 ≤ y) (hj' : ∀ j : ℕ, J < j → (M:ℝ)*y ≤ (j*Q:ℕ)) :
    10*(M:ℝ)*(∫ t in (0:ℝ)..1, rayValue r s x y m t) ≤
      ∑ i : Fin 6, ∑ j ∈ range 7, if J ≤ j then
        let c := jump r s i.val J j
        (c:ℝ)*widthAt r s N a i.val J j (decide (0 < c)) (M*x) (M*y) else 0 := by
  let X := (M:ℝ)*x
  let Y := (M:ℝ)*y
  let U := max X (startAt r s N a X Y)
  let q (i : Fin 6) (j : ℕ) :=
    proxyCut N a i.val J j (decide (0 < jump r s i.val J j)) X Y/(M:ℝ)
  have hstart : U/M ≤ x + Ray.entry x y (RayGeometry.corner r) (RayGeometry.corner s) m := by
    have h := startAt_le r s (X := X) hn hy hy' hm.le hl hh
    dsimp only [X,Y] at h
    rw [entry_dilate] at h
    apply (div_le_iff₀ Mpos).mpr
    apply h.trans_eq
    ring
  have bound := ray_le_signed r s x y m (U/M) J q hm hj hstart
  have cuts (i : Fin 6) (j : ℕ) (_ : j < 7) := by
    let L := max (U/(M:ℝ)) ((i:ℝ)/6)
    let R := ((i:ℝ)+1)/6
    let c := rowHeight r s i J j - previous (rowHeight r s i J) j
    show (0 < c → Ray.remainingWidth L R (cut x y m L J j) ≤ Ray.remainingWidth L R (q i j)) ∧
      (c < 0 → Ray.remainingWidth L R (q i j) ≤ Ray.remainingWidth L R (cut x y m L J j))
    have anti : Antitone (Ray.remainingWidth L R) :=
      fun z z' hz => sub_le_sub_left (min_le_min_left _ (max_le_max_left _ hz)) _
    by_cases hJ : j ≤ J
    · have hq : q i j = (i:ℝ)/6 := by
        simp only [q,proxyCut,ite_eq_left hJ,tick_dilate,mul_div_cancel_left₀ _ Mpos.ne']
      have hcut : cut x y m L J j = L := ite_eq_left hJ
      have hL : (i:ℝ)/6 ≤ L := le_max_right _ _
      simp [hq,hcut,Ray.remainingWidth,max_eq_left hL]
    · have hJ' : J < j := lt_of_not_ge hJ
      have hc : c = (jump r s i.val J j:ℝ) := row_delta_eq _ _ _ _ _ hJ'.le
      have hcut : cut x y m L J j = edge x y m j := ite_eq_right hJ
      have hq : q i j = crossAt N a j (decide (0 < jump r s i.val J j)) X Y / (M:ℝ) := by
        simp only [q,proxyCut,ite_eq_right hJ]
      rw [hcut,hq,hc]
      constructor
      · intro hp
        have hI : 0 < jump r s i.val J j := by exact_mod_cast hp
        rw [decide_eq_true hI]
        apply anti
        apply (div_le_iff₀ Mpos).mpr
        rw [mul_comm _ (M:ℝ), ← edge_dilate]
        exact crossAt_lower hn hm hh (hj' j hJ')
      · intro hn'
        have hI : ¬ 0 < jump r s i.val J j := by
          exact not_lt.mpr (by exact_mod_cast hn'.le)
        rw [decide_eq_false hI]
        by_cases ha : a = 0
        · subst a
          simp only [crossAt,Bool.false_eq_true,ite_false,ite_true,div_self Mpos.ne']
          have hR : R ≤ 1 := by
            have hi : (i:ℝ) ≤ 5 := by exact_mod_cast (show i.val ≤ 5 by omega)
            dsimp [R]; linarith
          unfold Ray.remainingWidth
          rw [min_eq_left (hR.trans (le_max_right L 1)),sub_self]
          exact sub_nonneg.mpr (min_le_left _ _)
        · apply anti
          apply (le_div_iff₀ Mpos).mpr
          rw [mul_comm _ (M:ℝ), ← edge_dilate]
          exact crossAt_upper hn (Nat.pos_of_ne_zero ha) hm hl (hj' j hJ')
  have hu := mul_le_mul_of_nonneg_left (bound cuts) Mpos.le
  rw [← mul_assoc, mul_comm (M:ℝ) 10] at hu
  apply hu.trans_eq
  unfold jumpUpper
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases hjj : J ≤ j
  · simp only [ite_eq_left hjj, row_delta_eq _ _ _ _ _ hjj]
    rw [mul_left_comm]
    exact congrArg (_ * ·) (scaled_width r s N a J j i _ X Y)
  · simp [ite_eq_right hjj,row_delta_eq_zero _ _ _ _ _ (lt_of_not_ge hjj)]

end Wavefront.CornerGeometry
end Radial1505

/- CornerCoordinates -/
namespace Radial1505
/-! A single choice of barycentric weights represents the point in
every reflected and transposed coordinate system. -/
open Wavefront.Corners
namespace Wavefront.CornerCoordinates
open IntegerRay BoardBoxes CornerScore

noncomputable def fraction (k d : ℕ) (x : ℝ) : ℝ := ((M:ℝ)*x-k)/d

theorem fraction_mem {k d : ℕ} {x : ℝ} (hd : 0 < d)
    (hl : k ≤ (M:ℝ)*x) (hh : (M:ℝ)*x ≤ k+(d:ℝ)) :
    fraction k d x ∈ Set.Icc (0:ℝ) 1 := by
  have hr : (0:ℝ) < d := by exact_mod_cast hd
  refine ⟨div_nonneg (sub_nonneg.mpr hl) hr.le,(div_le_iff₀ hr).2 ?_⟩
  linarith

noncomputable def blend {b : IntegerRay.Box} {x y : ℝ} (hb : aligned b) (h : holds b x y) : Blend :=
  bilinear (fraction b.x b.width x) (fraction b.y b.width y)
    (fraction_mem hb.1 h.1 h.2.1) (fraction_mem hb.1 h.2.2.1 h.2.2.2)

private theorem original (b : IntegerRay.Box) (axis : Fin 2) (r s : Bool)
    (u v : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    let w := bilinear u v hu hv
    let xv := (b.x:ℝ)+u*b.width
    let yv := (b.y:ℝ)+v*b.width
    let p := ChordBridge.chart axis xv yv
    let vs := coordinates b axis r s
    w.avg (fun z => (vs.1.get z:ℝ)) = (if r then M-p.1 else p.1) ∧
      w.avg (fun z => (vs.2.get z:ℝ)) = (if s then M-p.2 else p.2) := by
  fin_cases axis <;> cases r <;> cases s <;>
    simp [Blend.avg,bilinear,coordinates,transpose,vertexOffset,Four.map,Four.get,
      ChordBridge.chart,Fin.sum_univ_succ] <;> constructor <;> ring

theorem mean_coordinates {b : IntegerRay.Box} {x y : ℝ} (hb : aligned b) (h : holds b x y)
    (axis : Fin 2) (r s : Bool) :
    let vs := coordinates b axis r s
    let p := ChordBridge.chart axis x y
    (blend hb h).avg (fun z => (vs.1.get z:ℝ)) = M*RayGeometry.reflCoord r p.1 ∧
      (blend hb h).avg (fun z => (vs.2.get z:ℝ)) = M*RayGeometry.reflCoord s p.2 := by
  have hbase (k : ℕ) (u : ℝ) :
      (k:ℝ)+fraction k b.width u*b.width = (M:ℝ)*u := by
    have hd : (b.width:ℝ) ≠ 0 := by exact_mod_cast hb.1.ne'
    simp [fraction,div_mul_cancel₀ _ hd]
  have hh := original b axis r s _ _ (fraction_mem hb.1 h.1 h.2.1) (fraction_mem hb.1 h.2.2.1 h.2.2.2)
  dsimp only at hh ⊢
  rw [hbase,hbase] at hh
  change _ ∧ _ at hh
  dsimp only [blend]
  rw [hh.1,hh.2]
  fin_cases axis <;> cases r <;> cases s <;>
    simp [RayGeometry.reflCoord, ChordBridge.chart,mul_sub]

end Wavefront.CornerCoordinates
end Radial1505

/- CornerEnergy -/
namespace Radial1505
/-! Connect the four natural integer endpoint scores to the actual angular
energy. The geometric inputs are bounds on the two individual ray integrals. -/

open Finset Set MeasureTheory
namespace Wavefront.Corners

open CornerScore ChordBridge Angular ProfileCap Slices

private theorem squareVec_major (w : Blend) (B : IntegerRay.Box) (N a : ℕ)
    (axis : Fin 2) (neg : Bool) {F : ℝ} (hf : 0 ≤ F) (hc : F ≤ 31*IntegerRay.M)
    (hs : F ≤ w.avg (fun v =>
      ((rayVec B N a axis false neg).get v : ℝ) + ((rayVec B N a axis true (!neg)).get v : ℝ))) :
    F^2 ≤ w.avg (fun v => ((squareVec B N a axis neg).get v : ℝ)) := by
  let z := (rayVec B N a axis false neg).add (rayVec B N a axis true (!neg))
  let sq := z.map (fun x => x.natAbs^2)
  let cap := (31*IntegerRay.M)^2
  have hz : F ≤ w.avg (fun v => (z.get v : ℝ)) := by
    simpa only [z, Four.add, Four.get_zip, Int.cast_add] using hs
  change F^2 ≤ w.avg (fun v => ((if 4*cap < sq.sum then Four.fill cap else sq).get v : ℝ))
  by_cases h : 4*cap < sq.sum
  · simp only [ite_eq_left h, Four.get_fill, w.const]
    exact_mod_cast pow_le_pow_left₀ hf hc 2
  · simp only [ite_eq_right h, sq, Four.get_map, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs]
    exact (pow_le_pow_left₀ hf hz 2).trans (w.jensen_square (fun v => (z.get v : ℝ)))

/-- Once each positive ray is bounded by the common spatial blend of the
corresponding four integers, the computed pointwise score bounds J. -/
theorem energy_of_ray_bounds (w : Blend) (B : IntegerRay.Box) (N peak : ℕ)
    (x y : ℝ) (hN : 0 < N) (hscore : score B N ≤ N * peak)
    (hray : ∀ (axis : Fin 2) (r s : Bool) (a : ℕ), a < N →
      ∀ m ∈ Ioo ((a : ℝ)/N) (((a:ℝ)+1)/N),
      let p := chart axis x y
      10*(IntegerRay.M:ℝ)* rayIntegralAt r s p.1 p.2 m ≤
        w.avg (fun v => ((rayVec B N a axis r s).get v : ℝ))) :
    energy x y ≤ (peak:ℝ)/(100*IntegerRay.M^2) := by
  have hM : 0 < IntegerRay.M := by decide
  apply energy_of_corner_scores w hN hM (axisProfile x y)
    (fun axis neg i v => (squareVec B N i axis neg).get v) peak (axis_integrable x y)
  · intro axis neg a ha m hbin
    let p := chart axis x y
    let f := profile p.1 p.2 (radiusSq p.1 p.2) (signedSlope neg m)
    rw [axis_eq_chart]
    obtain ⟨hf, hc⟩ := chord_cap p.1 p.2 (radiusSq p.1 p.2) (signedSlope neg m)
    refine ⟨hf, squareVec_major w B N a axis neg ?_ ?_ ?_⟩
    · exact mul_nonneg (by positivity) hf
    · change 10*(IntegerRay.M:ℝ)*f ≤ 31*(IntegerRay.M:ℝ)
      change f ≤ 31/10 at hc
      have h := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 10*(IntegerRay.M:ℝ))
      linarith
    · have h₀ := hray axis false neg a ha m hbin
      have h₁ := hray axis true (!neg) a ha m hbin
      rw [w.add, profile_eq_rays, mul_add]
      exact add_le_add h₀ h₁
  · intro v
    exact (vertex_total_le_score B N v).trans hscore

end Wavefront.Corners
end Radial1505

/- CornerRayAssembly -/
namespace Radial1505
/-! Sum the local signed-jump bounds with one blend for the original
spatial box. Transposition and reflections preserve the four vertex labels. -/

open Finset MeasureTheory Set
namespace Wavefront.Corners

open IntegerRay CornerScore CornerGeometry RayGeometry JumpScale BoardBoxes
open ChordBridge ProfileCap

private theorem sum_from (J n : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range n, if J ≤ j then f j else 0) = ∑ u ∈ range (n-J), f (J+u) := by
  have h : (range n).filter (fun j => J ≤ j) = Finset.Ico J n := by
    ext j; simp only [mem_filter, Finset.mem_range, Finset.mem_Ico]; tauto
  rw [← sum_filter, h, sum_Ico_eq_sum_range]

private theorem rayVec_get_full (B : IntegerRay.Box) (N a : ℕ) (axis : Fin 2)
    (r s : Bool) (v : Fin 4) :
    let p := setup B N a axis r s
    ((rayVec B N a axis r s).get v : ℝ) =
      ∑ i : Fin 6, ∑ j ∈ range 7, if p.firstRow ≤ j then
        ((jumpVec p N a i j r s).get v : ℝ) else 0 := by
  intro p
  simp_rw [sum_from]
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range (7-p.firstRow),
    ((jumpVec p N a i (p.firstRow+j) r s).get v : ℝ)) 6]
  simp only [rayVec, fourSum_get, zero_add, Int.cast_sum, p]

/-- It suffices to prove the signed jump on the actual ray for the indices
visited by the integer score. The bound is independent of the slope inside
its bin, and the same blend is used for all four charts. -/
def LocalJumpBounds (w : Blend) (B : IntegerRay.Box) (N : ℕ) (x y : ℝ) : Prop :=
  ∀ (axis : Fin 2) (r s : Bool) (a : ℕ), a < N →
    let p := setup B N a axis r s
    let q := chart axis x y
    ∀ (i : Fin 6) (j : ℕ), p.firstRow ≤ j → j < 7 →
    let c := jump r s i.val p.firstRow j
    (c:ℝ) * widthAt r s N a i.val p.firstRow j (decide (0<c))
      (M*reflCoord r q.1) (M*reflCoord s q.2) ≤
      w.avg (fun v => ((jumpVec p N a i.val j r s).get v : ℝ))

private theorem holds_chart {B : IntegerRay.Box} {x y : ℝ} (h : holds B x y) (axis : Fin 2) :
    holds (transpose B axis) (chart axis x y).1 (chart axis x y).2 := by
  fin_cases axis
  · exact h
  · exact ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩

theorem ray_bound_of_jumps {B : IntegerRay.Box} {x y : ℝ} (hb : aligned B) (hxy : holds B x y)
    (w : Blend) {N : ℕ} (hN : 0 < N) (hj : LocalJumpBounds w B N x y)
    (axis : Fin 2) (r s : Bool) (a : ℕ) (ha : a < N) (m : ℝ)
    (hm : m ∈ Ioo ((a : ℝ)/N) (((a:ℝ)+1)/N)) :
    let q := chart axis x y
    10*(M:ℝ)*rayIntegralAt r s q.1 q.2 m ≤
      w.avg (fun v => ((rayVec B N a axis r s).get v : ℝ)) := by
  intro q
  let T := transpose B axis
  let p := setup B N a axis r s
  let Y := reflect s T.y T.width
  let J := Y/Q
  let xp := reflCoord r q.1
  let yp := reflCoord s q.2
  have hd : T.width = B.width := by fin_cases axis <;> rfl
  have hJ : p.firstRow = J := by change _ = reflect s _ T.width / Q; rw [hd]; rfl
  have hab := aligned_transpose hb axis
  have hqp := holds_chart hxy axis
  have hrow := reflected_holds hab.2.2.1 hqp.2.2.1 hqp.2.2.2 s
  change (Y:ℝ) ≤ M*yp ∧ (M:ℝ)*yp ≤ (Y:ℝ)+T.width at hrow
  obtain ⟨hboard,halign⟩ := hab.2.2.2 s
  have hY₀ : 0 ≤ (M:ℝ)*yp := (Nat.cast_nonneg _).trans hrow.1
  have hY₁ : (M:ℝ)*yp ≤ M := hrow.2.trans (by exact_mod_cast hboard)
  have hedges (j : ℕ) (h : J < j) : (M:ℝ)*yp ≤ ((j*Q:ℕ):ℝ) := by
    exact hrow.2.trans (by exact_mod_cast halign.trans (Nat.mul_le_mul_right Q h))
  have hmpos : 0 < m := (by positivity : 0 ≤ (a:ℝ)/N).trans_lt hm.1
  have hgeom := ray_width_bound r s xp yp m N a J hN hmpos hm.1.le hm.2.le hY₀ hY₁
    (first_row_le hrow.1) hedges
  apply hgeom.trans
  rw [← hJ]
  have hfull : (fun v => ((rayVec B N a axis r s).get v : ℝ)) =
      fun v => ∑ i : Fin 6, ∑ j ∈ range 7, if p.firstRow ≤ j then
        ((jumpVec p N a i.val j r s).get v : ℝ) else 0 :=
    funext (rayVec_get_full B N a axis r s)
  rw [hfull, w.sum]
  apply sum_le_sum
  intro i _
  rw [w.sum]
  apply sum_le_sum
  intro j hj7
  by_cases h : p.firstRow ≤ j
  · simp only [ite_eq_left h]
    exact hj axis r s a ha i j h (Finset.mem_range.mp hj7)
  · simp only [ite_eq_right h, w.const, le_refl]

theorem energy_of_local_jumps {B : IntegerRay.Box} {x y : ℝ}
    (hb : aligned B) (hxy : holds B x y) (N peak : ℕ) (hN : 0 < N)
    (hs : CornerScore.score B N ≤ N * peak)
    (hj : LocalJumpBounds (CornerCoordinates.blend hb hxy) B N x y) :
    energy x y ≤ (peak:ℝ)/(100*M^2) := by
  apply energy_of_ray_bounds (CornerCoordinates.blend hb hxy) B N peak x y hN hs
  intro axis r s a ha m hm
  exact ray_bound_of_jumps hb hxy _ hN hj axis r s a ha m hm

end Wavefront.Corners
end Radial1505

/- CornerAffine -/
namespace Radial1505
/-! Affine tails commute with a common spatial blend. -/
open Wavefront.Corners
namespace Wavefront.CornerGeometry
open IntegerRay

theorem avg_sub (w : Blend) (f g : Fin 4 → ℝ) :
    w.avg (fun z => f z-g z) = w.avg f-w.avg g := by
  simp [Blend.avg,mul_sub,Finset.sum_sub_distrib]

theorem avg_div (w : Blend) (f : Fin 4 → ℝ) (c : ℝ) :
    w.avg (fun z => f z/c) = w.avg f/c := by
  simp [Blend.avg,← mul_div_assoc,Finset.sum_div]

noncomputable def branches (r s : Bool) (N a i J j : ℕ) (pos : Bool) (X Y : ℝ) : Fin 4 → ℝ :=
  let R : ℝ := ((i+1)*Q:ℕ)
  ![Q,R-X,R-startAt r s N a X Y,R-proxyCut N a i J j pos X Y]

theorem width_branches (r s : Bool) (N a i J j : ℕ) (pos : Bool) (X Y : ℝ) :
    widthAt r s N a i J j pos X Y = max 0 (min4 (branches r s N a i J j pos X Y)) := by
  let R : ℝ := ((i+1)*Q:ℕ)
  let b := R-X
  let c := R-startAt r s N a X Y
  let d := R-proxyCut N a i J j pos X Y
  change max (0:ℝ) (min (Q:ℝ) (min b (min c d))) = max 0 (min (min (Q:ℝ) b) (min c d))
  ac_rfl

theorem branch_mean (r s : Bool) (N a i J j : ℕ) (pos : Bool) (w : Blend) (X Y : Fin 4 → ℝ)
    (k : Fin 4) :
    branches r s N a i J j pos (w.avg X) (w.avg Y) k =
      w.avg (fun z => branches r s N a i J j pos (X z) (Y z) k) := by
  let R : ℝ := ((i+1)*Q:ℕ)
  fin_cases k
  · exact (w.const _).symm
  · change R-w.avg X = w.avg (fun z => R-X z)
    rw [avg_sub,w.const]
  · change R-startAt r s N a (w.avg X) (w.avg Y) = w.avg (fun z => R-startAt r s N a (X z) (Y z))
    simp only [startAt,avg_sub,avg_div,w.const,w.add,w.smul]
  · change R-proxyCut N a i J j pos (w.avg X) (w.avg Y) = w.avg (fun z => R-proxyCut N a i J j pos (X z) (Y z))
    by_cases h : j ≤ J
    · simp [proxyCut,h,w.const]
    · cases pos <;> by_cases ha : a=0 <;>
        simp [proxyCut,h,crossAt,ha,avg_sub,avg_div,w.const,w.add,w.smul]

end Wavefront.CornerGeometry
end Radial1505

/- CornerRounding -/
namespace Radial1505
/-! Outward integer rounding at the four vertices. Numerators of the
start calculation may have either sign. -/
namespace Wavefront.CornerGeometry
open IntegerRay CornerScore

theorem floor_le_div (n d : ℤ) (hd : 0 < d) : ((n/d:ℤ):ℝ) ≤ (n:ℝ)/d := by
  apply (le_div_iff₀ (by exact_mod_cast hd : (0:ℝ)<d)).2
  exact_mod_cast (Int.le_ediv_iff_mul_le hd).mp (le_rfl : n/d ≤ n/d)

theorem div_le_ceil (n d : ℤ) (hd : 0 < d) : (n:ℝ)/d ≤ (ceilDiv n d:ℝ) := by
  have h := floor_le_div (-n) d hd
  simp only [Int.cast_neg,neg_div] at h
  simp only [ceilDiv,Int.cast_neg]
  linarith

set_option maxHeartbeats 2000000 in
theorem start_rounding (b : IntegerRay.Box) (N a : ℕ) (axis : Fin 2) (r s : Bool)
    (z : Fin 4) (hn : 0 < N) :
    let p := setup b N a axis r s
    (p.down.get z:ℝ) ≤ startAt r s N a (p.xs.get z) (p.ys.get z) ∧
      startAt r s N a (p.xs.get z) (p.ys.get z) ≤ (p.up.get z:ℝ) := by
  let x := (coordinates b axis r s).1.get z
  let y := (coordinates b axis r s).2.get z
  let v : ℤ := 2 * N * ((N:ℤ)*((IntegerRay.corner r:ℤ)-x) +
    ((if s then a+1 else a : ℕ):ℤ)*((IntegerRay.corner s:ℤ)-y))
  let d : ℤ := N * (N:ℤ) + (a+1:ℤ)^2
  have hd : 0 < d := by dsimp [d]; positivity
  have he : startAt r s N a x y = (x:ℝ)+(v:ℝ)/d := by
    simp only [v,d,startAt,Int.cast_mul,Int.cast_add,Int.cast_ofNat,Int.cast_natCast,Int.cast_pow,
      Int.cast_sub,Int.cast_one]
    ring
  simp only [setup,Four.get_zip]
  change ((x+v/d:ℤ):ℝ) ≤ startAt r s N a x y ∧
    startAt r s N a x y ≤ ((x+ceilDiv v d:ℤ):ℝ)
  rw [he]
  constructor
  · rw [Int.cast_add x (v/d)]
    exact add_le_add_right (floor_le_div v d hd) _
  · rw [Int.cast_add x (ceilDiv v d)]
    exact add_le_add_right (div_le_ceil v d hd) _

theorem crossing_rounding (p : Setup) (N a j : ℕ) (z : Fin 4) :
    ((crossingVec p N a j true).get z : ℝ) ≤ crossAt N a j true (p.xs.get z) (p.ys.get z) ∧
    crossAt N a j false (p.xs.get z) (p.ys.get z) ≤ ((crossingVec p N a j false).get z : ℝ) := by
  let v : ℤ := (N:ℤ)*((j:ℤ)*Q-p.ys.get z)
  have hv : (v:ℝ) = (N:ℝ)*((j*Q:ℕ)- (p.ys.get z:ℝ)) := by push_cast [v]; rfl
  constructor
  · simp only [crossingVec,ite_true,Four.get_zip,Four.get_map,Int.cast_add,crossAt]
    apply add_le_add_right
    have h := floor_le_div v ((a:ℤ)+1) (by positivity)
    simpa only [hv,Int.cast_add,Int.cast_natCast,Int.cast_one] using h
  · by_cases ha : a = 0
    · subst a
      simp [crossAt,crossingVec,Four.get_fill]
    · simp only [crossingVec,Bool.false_eq_true,ite_false,ite_eq_right ha,Four.get_zip,Four.get_map,
        Int.cast_add,crossAt]
      apply add_le_add_right
      have h := div_le_ceil v a (by exact_mod_cast Nat.pos_of_ne_zero ha)
      simpa only [hv,Int.cast_natCast] using h

end Wavefront.CornerGeometry
end Radial1505

/- CornerProof -/
namespace Radial1505
/-! Soundness of the four-corner integer score for the density field. -/
open Wavefront.Corners
namespace Wavefront.CornerProof
open IntegerRay CornerGeometry CornerScore CornerCoordinates ChordBridge RayGeometry

private theorem bounds_at (p : Setup) (N a i j : ℕ) (upper : Bool) (k v : Fin 4) :
    let R : ℝ := ((i+1)*Q:ℕ)
    bounds p N a i j upper k v =
      ![(Q:ℝ),R-(p.xs.get v:ℝ),
        R-(if upper then (p.down.get v:ℝ) else (p.up.get v:ℝ)),
        if j=p.firstRow then (Q:ℝ) else R-((crossingVec p N a j upper).get v:ℝ)] k := by
  fin_cases k <;> cases upper <;> by_cases h : j=p.firstRow <;>
    simp [bounds,branchVectors,remaining,Four.get_fill,Four.get_map,h]

private theorem vertex_bounds (B : IntegerRay.Box) (N a i j : ℕ) (axis : Fin 2) (r s : Bool)
    (hn : 0 < N) (k v : Fin 4) (hj : (setup B N a axis r s).firstRow ≤ j) :
    let p := setup B N a axis r s
    let X : ℝ := p.xs.get v
    let Y : ℝ := p.ys.get v
    branches r s N a i p.firstRow j true X Y k ≤ bounds p N a i j true k v ∧
      bounds p N a i j false k v ≤ branches r s N a i p.firstRow j false X Y k := by
  intro p X Y
  have hr := start_rounding B N a axis r s v hn
  change ((p.down.get v:ℝ) ≤ startAt r s N a X Y ∧ startAt r s N a X Y ≤ (p.up.get v:ℝ)) at hr
  have hc := crossing_rounding p N a j v
  rw [bounds_at,bounds_at]
  let R : ℝ := ((i+1)*Q:ℕ)
  fin_cases k
  · exact ⟨le_rfl,le_rfl⟩
  · exact ⟨le_rfl,le_rfl⟩
  · exact ⟨sub_le_sub_left hr.1 R,sub_le_sub_left hr.2 R⟩
  · change R-proxyCut N a i p.firstRow j true X Y ≤
        (if j=p.firstRow then (Q:ℝ) else R-((crossingVec p N a j true).get v:ℝ)) ∧
       (if j=p.firstRow then (Q:ℝ) else R-((crossingVec p N a j false).get v:ℝ)) ≤
        R-proxyCut N a i p.firstRow j false X Y
    by_cases h : j=p.firstRow
    · simp [proxyCut,h,R,Nat.cast_mul,Nat.cast_add,add_mul]
    · change p.firstRow ≤ j at hj
      have hlt : ¬ j ≤ p.firstRow := by omega
      simp only [proxyCut,ite_eq_right hlt,ite_eq_right h]
      exact ⟨sub_le_sub_left hc.1 R,sub_le_sub_left hc.2 R⟩

set_option maxHeartbeats 1500000 in
theorem all_jumps {B : IntegerRay.Box} {x y : ℝ} (hb : BoardBoxes.aligned B)
    (hxy : BoardBoxes.holds B x y) (N : ℕ) (hn : 0 < N) :
    LocalJumpBounds (blend hb hxy) B N x y := by
  let w := blend hb hxy
  intro axis r s a _ p q i j hj _
  let c := JumpScale.jump r s i.val p.firstRow j
  let X (z : Fin 4) : ℝ := p.xs.get z
  let Y (z : Fin 4) : ℝ := p.ys.get z
  let pos := decide (0 < c)
  let A (k : Fin 4) := branches r s N a i.val p.firstRow j pos (w.avg X) (w.avg Y) k
  let av (k z : Fin 4) := branches r s N a i.val p.firstRow j pos (X z) (Y z) k
  let hi := bounds p N a i.val j true
  let lo := bounds p N a i.val j false
  have ha (k : Fin 4) : A k = w.avg (av k) := branch_mean ..
  obtain ⟨pick,useLower,hchoice⟩ := jumpVec_eq_vertexJump p N a i.val j r s
  have hpx := mean_coordinates hb hxy axis r s
  change w.avg X = M*reflCoord r q.1 ∧ w.avg Y = M*reflCoord s q.2 at hpx
  change (c:ℝ)*widthAt r s N a i.val p.firstRow j pos (M*reflCoord r q.1) (M*reflCoord s q.2) ≤ _
  rw [← hpx.1, ← hpx.2,width_branches]
  simp_rw [hchoice]
  change (c:ℝ)*max 0 (min4 A) ≤ w.avg (vertexJump (c:ℝ) pick useLower hi lo)
  by_cases hp : 0 < c
  · have hh (k v : Fin 4) : av k v ≤ hi k v := by
      dsimp only [av]
      rw [show pos = true from decide_eq_true hp]
      exact (vertex_bounds B N a i.val j axis r s hn k v hj).1
    have h := signed_jump_major w (c:ℝ) pick useLower A av hi av ha hh (fun _ _ => le_rfl)
    have hc : (0:ℝ)<c := by exact_mod_cast hp
    have he : vertexJump (c:ℝ) pick useLower hi av = vertexJump (c:ℝ) pick useLower hi lo := by
      funext v
      simp only [vertexJump,ite_eq_left hc]
    rwa [he] at h
  · have hh (k v : Fin 4) : lo k v ≤ av k v := by
      dsimp only [av]
      rw [show pos = false from decide_eq_false hp]
      exact (vertex_bounds B N a i.val j axis r s hn k v hj).2
    have h := signed_jump_major w (c:ℝ) pick useLower A av av lo ha (fun _ _ => le_rfl) hh
    have hc : ¬(0:ℝ)<c := by exact_mod_cast hp
    have he : vertexJump (c:ℝ) pick useLower av lo = vertexJump (c:ℝ) pick useLower hi lo := by
      funext v
      simp only [vertexJump,ite_eq_right hc]
    rwa [he] at h

theorem energy_of_corner_score {B : IntegerRay.Box} {x y : ℝ} (hb : BoardBoxes.aligned B)
    (hxy : BoardBoxes.holds B x y) {N peak : ℕ} (hn : 0 < N)
    (hs : CornerScore.score B N ≤ N*peak) :
    ProfileCap.energy x y ≤ (peak:ℝ)/(100*(M:ℝ)^2) :=
  energy_of_local_jumps hb hxy N peak hn hs (all_jumps hb hxy N hn)

end Wavefront.CornerProof
end Radial1505

/- CornerCover -/
namespace Radial1505
/-! From a checked spatial root, or a family of roots at independently
chosen depths, to the actual angular integral throughout the board. -/
namespace Wavefront.CornerCover
open BoxCover ProfileCap IntegerRay

def rootBound (i j : Fin 6) : Prop :=
  ∀ x y, x ≤ y → contains (root i j) x y → energy x y ≤ 328014/100000

theorem from_corner {i j : Fin 6} (hij : i ≤ j) {d : ℕ}
    (hc : check CornerRegions.leaf d (root i j) = true) : rootBound i j := by
  intro x y hxy h
  apply check_sound (leaf := CornerRegions.leaf) (P := fun x y => energy x y ≤ 328014/100000)
    _ d _ hc hxy ⟨i.isLt,j.isLt⟩ hij h
  intro b hb _ hh x y _ hh'
  obtain ⟨hl,n,hn,hs⟩ := of_decide_eq_true hh
  have hv := CornerProof.energy_of_corner_score (peak := RegionalWideScores.peak) (BoardBoxes.aligned_integerBox b hb hl)
    (BoxCover.integer_box_contains (le_trans hl (by decide)) hh') hn (by simpa only [Nat.mul_comm] using hs)
  norm_num [RegionalWideScores.peak,M,Q] at hv
  linarith

theorem whole_square (h : ∀ i j : Fin 6, i ≤ j → rootBound i j) {x y : ℝ}
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) : energy x y ≤ 328014/100000 := by
  have upper {u v : ℝ} (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) (huv : u ≤ v) :
      energy u v ≤ 328014/100000 :=
    h (bin 6 (by norm_num) u) (bin 6 (by norm_num) v) (bin_mono 6 (by norm_num) huv)
      u v huv ⟨bin_contains 6 (by norm_num) hu,bin_contains 6 (by norm_num) hv⟩
  rcases le_total x y with hxy | hyx
  · exact upper hx hy hxy
  · rw [energy_swap]
    exact upper hy hx hyx

end Wavefront.CornerCover
end Radial1505
