import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.ArcUniform

/-!
Sub1. An unconditional discrete fourth moment for reciprocal pencils.
For x=(u,v) with M/8<=u<=M, 0<=v<=L<=M put g_c(x)=v^2/(u+c*v).
No denominator vanishes on 0<=c<=1. The horizontal character sum on the
full (2M+1) by (2L+1) grid eliminates every x+y != z+w exactly.
On the remaining quadruples the signed difference of g_c times the four
denominators collapses from degree three to A+c*B. With S=x+y=(a,b),
X=x-y and Y=z-w, we prove 8*(a*B-b*A)=det(S,X)det(S,Y)det(X,Y).
Hence the physical angular grid has at most one uncharged central cell,
with a reciprocal-distance sum for the rest. Parallel frames are counted
separately by primitive integer lines, including zero vectors; nonparallel
frames use square-mean inverse-determinant rows.
For C>=M^2, Z>=max(1,M L^2), the normalized fourth moment over i=1..C,
d=1..Z and the two horizontal grids of
  sum_x b_i(x) e(alpha*u + beta*v + d*(M/(64 L^2))*g_{i/C}(x))
is at most 60000000 M^4 (1 + log C + rayLog(2M))^4, on every subset
of the indicated box with arbitrary |b_i|<=1. This auxiliary theorem is
not a bound on the final Goldbach statement.
-/

/- RayChord2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


abbrev Ray := ℤ × ℤ

def wedge (x y : Ray) := x.1*y.2-x.2*y.1
def triArea (S X Y : Ray) := wedge S X * wedge S Y * wedge X Y

def baseLine (c : ℝ) (x : Ray) := (x.1:ℝ)+c*x.2
def bend (c : ℝ) (x : Ray) := (x.2:ℝ)^2/baseLine c x
def bendDelta (x y z w : Ray) (c : ℝ) :=
  bend c x + bend c y - bend c z - bend c w
def chord (x y z w : Ray) (c : ℝ) :=
  baseLine c x * baseLine c y * baseLine c z * baseLine c w

def affineChord (a b u v r s c : ℝ) :=
  let x := u+c*v
  let y := (a-u)+c*(b-v)
  let z := r+c*s
  let w := (a-r)+c*(b-s)
  v^2*y*z*w+(b-v)^2*x*z*w-s^2*x*y*w-(b-s)^2*x*y*z

def interceptChord (a b u v r s : ℝ) :=
  (v^2*a-2*u*v*b)*r*(a-r)-(s^2*a-2*r*s*b)*u*(a-u)+b^2*u*r*(u-r)

set_option maxHeartbeats 600000 in
theorem affineChord_linear (a b u v r s c : ℝ) :
    affineChord a b u v r s c =
      interceptChord a b u v r s + c*interceptChord b a v u s r := by
  unfold affineChord interceptChord
  ring

theorem affineChord_det (a b u v r s : ℝ) :
    8*(a*interceptChord b a v u s r-b*interceptChord a b u v r s) =
    (a*(2*v-b)-b*(2*u-a))*(a*(2*s-b)-b*(2*r-a))*
    ((2*u-a)*(2*s-b)-(2*v-b)*(2*r-a)) := by
  unfold interceptChord
  ring

theorem chord_cleared {x y z w : Ray} {c : ℝ} (hs : x+y=z+w)
    (hx : 0 < baseLine c x) (hy : 0 < baseLine c y)
    (hz : 0 < baseLine c z) (hw : 0 < baseLine c w) :
    bendDelta x y z w c * chord x y z w c =
      affineChord (x+y).1 (x+y).2 x.1 x.2 z.1 z.2 c := by
  have h : bendDelta x y z w c * chord x y z w c =
      (x.2:ℝ)^2*baseLine c y*baseLine c z*baseLine c w+
      (y.2:ℝ)^2*baseLine c x*baseLine c z*baseLine c w-
      (z.2:ℝ)^2*baseLine c x*baseLine c y*baseLine c w-
      (w.2:ℝ)^2*baseLine c x*baseLine c y*baseLine c z := by
    unfold bendDelta bend chord
    field_simp
  have he : ((x+y).1:ℝ)-x.1=y.1 := by simp
  have hf : ((x+y).2:ℝ)-x.2=y.2 := by simp
  have hg : ((x+y).1:ℝ)-z.1=w.1 := by rw [hs];simp
  have hh : ((x+y).2:ℝ)-z.2=w.2 := by rw [hs];simp
  rw [h,affineChord,he,hf,hg,hh]
  rfl

def chordOpen (x y z w : Ray) (c : ℝ) :=
  0 < baseLine c x ∧ 0 < baseLine c y ∧ 0 < baseLine c z ∧ 0 < baseLine c w

theorem horizontal_affine {x y z w : Ray} (hs : x+y=z+w) :
    ∃ A B : ℝ,
      (∀ c, chordOpen x y z w c → bendDelta x y z w c * chord x y z w c = A+c*B) ∧
      8*(((x+y).1:ℝ)*B-((x+y).2:ℝ)*A) =
        triArea (x+y) (x-y) (z-w) := by
  let S := x+y
  refine ⟨interceptChord S.1 S.2 x.1 x.2 z.1 z.2,interceptChord S.2 S.1 x.2 x.1 z.2 z.1,
    fun c h => (chord_cleared hs h.1 h.2.1 h.2.2.1 h.2.2.2).trans
      (affineChord_linear _ _ _ _ _ _ _),?_⟩
  rw [show x-y = x+x-(x+y) by abel,show z-w = z+z-(x+y) by rw [hs];abel]
  dsimp only [S]
  rw [affineChord_det]
  unfold triArea wedge
  simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,Int.cast_mul,Int.cast_sub,
    Int.cast_add]
  ring

theorem chord_transverse {x y z w : Ray} {c d : ℝ} (hs : x+y=z+w)
    (hc : chordOpen x y z w c) (hd : chordOpen x y z w d) :
    (triArea (x+y) (x-y) (z-w):ℝ)*(d-c) =
      8*(baseLine c (x+y)*(bendDelta x y z w d*chord x y z w d) -
          baseLine d (x+y)*(bendDelta x y z w c*chord x y z w c)) := by
  obtain ⟨A,B,h,he⟩ := horizontal_affine hs
  rw [h c hc,h d hd,←he]
  unfold baseLine
  ring

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- RayBound5 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


structure RayBox (U V : ℝ) (x : Ray) : Prop where
  hv : 0 < V
  hvu : V ≤ U
  lo : U/8 ≤ x.1
  hi : (x.1:ℝ) ≤ U
  bot : (0:ℝ) ≤ x.2
  top : (x.2:ℝ) ≤ V

def tilt (U V c : ℝ) (x : Ray) := U/(64*V^2)*bend c x
def tiltGap (U V c : ℝ) (x y z w : Ray) := tilt U V c x + tilt U V c y - tilt U V c z - tilt U V c w

theorem RayBox.bound {x : Ray} {U V c : ℝ} (h : RayBox U V x) (hc : 0≤c) (hc1 : c≤1) :
    0 < baseLine c x ∧ baseLine c x ≤ 2*U ∧ 0 ≤ tilt U V c x ∧ tilt U V c x ≤ 1/8 := by
  have hv := h.hv
  have hu := hv.trans_le h.hvu
  have h1 : U/8 ≤ baseLine c x := h.lo.trans (le_add_of_nonneg_right (mul_nonneg hc h.bot))
  have h2 : baseLine c x ≤ 2*U :=
    (add_le_add h.hi (mul_le_mul hc1 (h.top.trans h.hvu) h.bot zero_le_one)).trans_eq (by ring)
  have hb : 0 < baseLine c x := lt_of_lt_of_le (by positivity) h1
  unfold tilt bend
  refine ⟨hb,h2,by positivity,?_⟩
  calc
    _ ≤ U/(64*V^2)*(V^2/(U/8)) :=
      mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
        (pow_le_pow_left₀ h.bot h.top 2) (by positivity) h1) (by positivity)
    _ = _ := by field_simp;norm_num

structure FourRays (U V : ℝ) (x y z w : Ray) : Prop where
  xmem : RayBox U V x
  ymem : RayBox U V y
  zmem : RayBox U V z
  wmem : RayBox U V w
  balanced : x+y=z+w

namespace FourRays

variable {x y z w : Ray} {U V c d : ℝ} (h : FourRays U V x y z w)
include h

theorem bounds (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    chordOpen x y z w c ∧ |baseLine c (x+y)| ≤ 4*U ∧
    |chord x y z w c| ≤ (2*U)^4 ∧ |tiltGap U V c x y z w| ≤ 1/2 := by
  obtain ⟨hx,hx',h1,h1'⟩ := h.xmem.bound hc hc1
  obtain ⟨hy,hy',h2,h2'⟩ := h.ymem.bound hc hc1
  obtain ⟨hz,hz',h3,h3'⟩ := h.zmem.bound hc hc1
  obtain ⟨hw,hw',h4,h4'⟩ := h.wmem.bound hc hc1
  refine ⟨⟨hx,hy,hz,hw⟩,?_,?_,?_⟩
  · have he : baseLine c (x+y) = baseLine c x + baseLine c y := by
      simp only [baseLine,Prod.fst_add,Prod.snd_add,Int.cast_add];ring
    rw [he,abs_of_pos (by positivity)]
    linarith
  · unfold chord
    rw [abs_of_pos (by positivity)]
    exact (show _ ≤ (2*U)*(2*U)*(2*U)*(2*U) from
      mul_le_mul (mul_le_mul (mul_le_mul hx' hy' hy.le (hx.le.trans hx')) hz' hz.le
        (by have := hx.le.trans hx';positivity)) hw' hw.le (by have := hx.le.trans hx';positivity)
      ).trans_eq (by ring)
  unfold tiltGap
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem slope_decay (hc : 0 ≤ c) (hc1 : c ≤ 1) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hmin : |tiltGap U V c x y z w| ≤ |tiltGap U V d x y z w|) :
    |(triArea (x+y) (x-y) (z-w):ℝ)| * |d-c| ≤
      65536*U^4*V^2*|tiltGap U V d x y z w| := by
  have hv := h.xmem.hv
  have hu := hv.trans_le h.xmem.hvu
  obtain ⟨h1,h2,h3,_⟩ := h.bounds hc hc1
  obtain ⟨h4,h5,h6,_⟩ := h.bounds hd hd1
  have he (t : ℝ) : bendDelta x y z w t = 64*V^2/U*tiltGap U V t x y z w := by
    unfold bendDelta tiltGap tilt;field_simp
  rw [←abs_mul,chord_transverse h.balanced h1 h4,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8)]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num : (0:ℝ)≤8)).trans ?_
  rw [he c,he d]
  simp only [abs_mul,abs_of_pos (by positivity : 0 < 64*V^2/U)]
  calc
    _ ≤ 8*(4*U*(64*V^2/U*|tiltGap U V d x y z w| *(2*U)^4) +
             4*U*(64*V^2/U*|tiltGap U V d x y z w| *(2*U)^4)) := by gcongr
    _ = _ := by field_simp;ring

end FourRays


def rayDrift (Z : ℕ) (x : ℝ) := ∑ j ∈ Icc 1 Z, e (j*x)

theorem rayDrift_le (Z : ℕ) (x : ℝ) : ‖rayDrift Z x‖ ≤ Z := by
  exact (norm_sum_le _ _).trans_eq (by simp [norm_e,Nat.card_Icc,nsmul_eq_mul])

theorem rayDrift_decay (Z : ℕ) {x : ℝ} (h : |x| ≤ 1/2) :
    ‖rayDrift Z x‖ * |x| ≤ 1 := by
  by_cases hx : x=0
  · simp [hx]
  have he : ‖rayDrift Z x‖ = ‖rayDrift Z |x|‖ := by
    rcases le_total 0 x with h'|h'
    · rw [abs_of_nonneg h']
    rw [abs_of_nonpos h']
    have hh : rayDrift Z (-x) = star (rayDrift Z x) := by
      unfold rayDrift
      rw [star_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_neg,e_neg]
    rw [hh,norm_star]
  rw [he]
  have h1 := (le_div_iff₀ (by positivity : 0 < 2*|x|)).mp (geom_wave (a:=1) (b:=Z) |x| (by positivity) h)
  unfold rayDrift
  linarith only [h1]

theorem grid_pull {i j C : ℕ} (hc : 1 ≤ C) :
    |(j:ℝ)-i| = (C:ℝ)*|grid C j-grid C i| := by
  have hc0 : (0:ℝ)<C := by positivity
  unfold grid
  rw [←sub_div,abs_div,abs_of_pos hc0,mul_div_cancel₀ _ hc0.ne']

theorem grid_Icc_unit {i C : ℕ} (hi : i ∈ Icc 1 C) :
    0 ≤ grid C i ∧ grid C i ≤ 1 := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hi
  have hc0 : (0:ℝ)<C := by exact_mod_cast h1.trans h2
  exact ⟨by unfold grid;positivity,(div_le_one hc0).mpr (Nat.cast_le.mpr h2)⟩

theorem FourRays.pointwise {x y z w : Ray} {U V : ℝ} {i j C : ℕ}
    (h : FourRays U V x y z w) (hi : i ∈ Icc 1 C) (hj : j ∈ Icc 1 C)
    (hmin : |tiltGap U V (grid C i) x y z w| ≤ |tiltGap U V (grid C j) x y z w|)
    (Z : ℕ) :
    ‖rayDrift Z (tiltGap U V (grid C j) x y z w)‖ *
      |(triArea (x+y) (x-y) (z-w):ℝ)| * |(j:ℝ)-i| ≤ (C:ℝ)*(65536*U^4*V^2) := by
  obtain ⟨h1,h2⟩ := grid_Icc_unit hi
  obtain ⟨h3,h4⟩ := grid_Icc_unit hj
  have hC := (mem_Icc.mp hi).1.trans (mem_Icc.mp hi).2
  let D := |(triArea (x+y) (x-y) (z-w):ℝ)|
  let f := tiltGap U V (grid C j) x y z w
  have hd := rayDrift_decay Z (h.bounds h3 h4).2.2.2
  rw [grid_pull hC]
  calc
    _ = ‖rayDrift Z f‖ * C * (D * |grid C j-grid C i|) := by ring
    _ ≤ ‖rayDrift Z f‖ * C * (65536*U^4*V^2 * |f|) :=
      mul_le_mul_of_nonneg_left (h.slope_decay h1 h2 h3 h4 hmin) (by positivity)
    _ = C*(65536*U^4*V^2)*(‖rayDrift Z f‖ * |f|) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hd


theorem ray_gap_row {C i : ℕ} (hi : i ∈ Icc 1 C) :
    ∑ j ∈ Icc 1 C, inverseGap i j ≤ 3*(1+Real.log C) := by
  let J := Icc 1 C
  have hC := (mem_Icc.mp hi).1.trans (mem_Icc.mp hi).2
  let L := J.filter (fun j => j < i)
  let H := J.filter (fun j => i < j)
  let D := J.filter (fun j => j = i)
  have he : (∑ j ∈ J, inverseGap i j) =
      (∑ j ∈ L, inverseGap i j) + (∑ j ∈ H, inverseGap i j) + ∑ j ∈ D, inverseGap i j := by
    unfold L H D
    rw [sum_filter,sum_filter,sum_filter,←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy j i with h|h|h
    · simp [h,h.not_gt,h.ne]
    · subst j;simp
    simp [h,h.not_gt,h.ne']
  have hsum : ∑ j ∈ Icc 1 (C), 1/(j:ℝ) ≤ (1+Real.log C) := by
    simpa using sum_Icc_inv_le (C) (by omega)
  have hL : (∑ j ∈ L, inverseGap i j) ≤ (1+Real.log C) := by
    have hin : Set.InjOn (fun j => i-j) ↑L := by
      intro j hj k hk he
      have hj' := (mem_filter.mp hj).2
      have hk' := (mem_filter.mp hk).2
      dsimp only at he;omega
    have hs : L.image (fun j => i-j) ⊆ Icc 1 (C) := by
      intro d hd
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
      have hj' := (mem_filter.mp hj).2
      exact mem_Icc.mpr ⟨by omega,(Nat.sub_le i j).trans (mem_Icc.mp hi).2⟩
    refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg hs
      (fun _ _ _ => by positivity)).trans hsum)
    rw [sum_image hin]
    refine sum_le_sum fun j hj => ?_
    have h := (mem_filter.mp hj).2
    rw [inverseGap,ite_eq_right h.ne',abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le)),
      Nat.cast_sub h.le]
  have hH : (∑ j ∈ H, inverseGap i j) ≤ (1+Real.log C) := by
    have hin : Set.InjOn (fun j => j-i) ↑H := by
      intro j hj k hk he
      have hj' := (mem_filter.mp hj).2
      have hk' := (mem_filter.mp hk).2
      dsimp only at he;omega
    have hs : H.image (fun j => j-i) ⊆ Icc 1 (C) := by
      intro d hd
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
      obtain ⟨hj,h⟩ := mem_filter.mp hj
      exact mem_Icc.mpr ⟨by omega,(Nat.sub_le j i).trans (mem_Icc.mp hj).2⟩
    refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg hs
      (fun _ _ _ => by positivity)).trans hsum)
    rw [sum_image hin]
    refine sum_le_sum fun j hj => ?_
    have h := (mem_filter.mp hj).2
    rw [inverseGap,ite_eq_right h.ne,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le)),Nat.cast_sub h.le]
  have hD : (∑ j ∈ D, inverseGap i j) ≤ 1 := by
    have hs : D ⊆ {i} := fun j hj => mem_singleton.mpr (mem_filter.mp hj).2
    exact (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => inverseGap_nn i j)).trans_eq
      (by simp [inverseGap])
  rw [he];linarith only [hL,hH,hD,Real.log_nonneg (by exact_mod_cast hC : (1:ℝ) ≤ C)]


def rayMass (U V : ℝ) (C Z : ℕ) (x y z w : Ray) : ℝ :=
  ∑ i ∈ Icc 1 C, ‖rayDrift Z (tiltGap U V (grid C i) x y z w)‖

def rayCost (U V : ℝ) (C : ℕ) :=
  3*(1+Real.log C)*(C:ℝ)*(65536*U^4*V^2)

theorem FourRays.mass {x y z w : Ray} {U V : ℝ} {C : ℕ}
    (h : FourRays U V x y z w) (hC : 1 ≤ C)
    (hd : triArea (x+y) (x-y) (z-w) ≠ 0) (Z : ℕ) :
    rayMass U V C Z x y z w ≤ Z +
      rayCost U V C / |(triArea (x+y) (x-y) (z-w):ℝ)| := by
  let D := |(triArea (x+y) (x-y) (z-w):ℝ)|
  have hd0 : 0 < D := abs_pos.mpr (by exact_mod_cast hd)
  let A := (C:ℝ)*(65536*U^4*V^2)/D
  let f := fun i => tiltGap U V (grid C i) x y z w
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image (Icc 1 C) (fun i => |f i|) (nonempty_Icc.mpr hC)
  calc
    _ ≤ ∑ j ∈ Icc 1 C, ((if i=j then (Z:ℝ) else 0) + inverseGap i j*A) := by
      refine sum_le_sum fun j hj => ?_
      by_cases he : i=j
      · rw [ite_eq_left he]
        exact (rayDrift_le _ _).trans (le_add_of_nonneg_right
          (mul_nonneg (inverseGap_nn _ _) (by unfold A;positivity)))
      rw [ite_eq_right he,zero_add,inverseGap,ite_eq_right he,abs_sub_comm]
      have hs : 0 < |(j:ℝ)-i| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast (Ne.symm he)))
      unfold A
      rw [one_div,inv_mul_eq_div,le_div_iff₀ hs,le_div_iff₀ hd0,mul_right_comm]
      exact h.pointwise hi hj (hmin j hj) Z
    _ = (Z:ℝ) + (∑ j ∈ Icc 1 C, inverseGap i j)*A := by
      rw [sum_add_distrib,←sum_mul,sum_ite_eq,ite_eq_left hi]
    _ ≤ (Z:ℝ) + 3*(1+Real.log C)*A := add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (ray_gap_row hi) (by unfold A;positivity))
    _ = _ := by unfold A D rayCost;ring


def lineWeight (x y : Ray) := 1/|(wedge x y : ℝ)|
def paraWeight (x y : Ray) : ℝ := if wedge x y = 0 then 1 else 0

def triShell (S X Y : Ray) := paraWeight S X + paraWeight S Y + paraWeight X Y
def triWeight (S X Y : Ray) :=
  lineWeight S X * lineWeight S Y + lineWeight S X * lineWeight X Y + lineWeight S Y * lineWeight X Y

theorem triWeight_nn (S X Y : Ray) : 0 ≤ triWeight S X Y := by
  unfold triWeight lineWeight;positivity

theorem triShell_nn (S X Y : Ray) : 0 ≤ triShell S X Y := by
  unfold triShell paraWeight;split_ifs <;> norm_num

theorem three_product (S X Y : Ray) (hd : triArea S X Y ≠ 0) :
    1 ≤ triWeight S X Y ^3 * |(triArea S X Y:ℝ)|^2 := by
  let a := lineWeight S X
  let b := lineWeight S Y
  let c := lineWeight X Y
  have ha : 0 ≤ a := by unfold a lineWeight;positivity
  have hb : 0 ≤ b := by unfold b lineWeight;positivity
  have hc : 0 ≤ c := by unfold c lineWeight;positivity
  have h : a*b*c* |(triArea S X Y:ℝ)| = 1 := by
    have hn : |(triArea S X Y:ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast hd)
    rw [show a*b*c = 1/|(triArea S X Y:ℝ)| by
      unfold a b c lineWeight triArea
      simp only [Int.cast_mul,abs_mul]
      simp only [one_div,mul_inv_rev];ring]
    exact one_div_mul_cancel hn
  let w := a*b + a*c + b*c
  have h1 : a*b ≤ w := by unfold w;linarith only [mul_nonneg ha hc,mul_nonneg hb hc]
  have h2 : a*c ≤ w := by unfold w;linarith only [mul_nonneg ha hb,mul_nonneg hb hc]
  have h3 : b*c ≤ w := by unfold w;linarith only [mul_nonneg ha hb,mul_nonneg ha hc]
  have hw : 0 ≤ w := (by positivity : 0≤a*b).trans h1
  calc
    _ = (a*b*c* |(triArea S X Y:ℝ)|)^2 := by rw [h,one_pow]
    _ = a*b*(a*c)*(b*c)* |(triArea S X Y:ℝ)|^2 := by ring
    _ ≤ w*w*w* |(triArea S X Y:ℝ)|^2 := by gcongr
    _ = _ := by change _ = w^3*_;ring

theorem interp_weight {x M T A Z : ℝ} {S X Y : Ray}
    (hd : triArea S X Y ≠ 0) (hM : 0<M) (ht : 0≤T)
    (hz : 0<Z) (ha : A^2 ≤ T^3*Z^2)
    (hx : x≤M*Z) (hx' : x≤M*A/|(triArea S X Y:ℝ)|) :
    x ≤ M*Z*T*triWeight S X Y := by
  let D := |(triArea S X Y:ℝ)|
  have h0 : 0<D := abs_pos.mpr (by exact_mod_cast hd)
  have hw := triWeight_nn S X Y
  by_cases hx0 : 0<x
  swap
  · exact (le_of_not_gt hx0).trans (by positivity)
  have h1 : x*D ≤ M*A := (le_div_iff₀ h0).mp hx'
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0:ℕ)) (by positivity)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos h0)
  calc
    _ = x*(x*D)^2 := by ring
    _ ≤ M*Z*(M*A)^2 := mul_le_mul hx (pow_le_pow_left₀ (by positivity) h1 2)
      (sq_nonneg _) (by positivity)
    _ = M^3*Z*A^2 := by ring
    _ ≤ M^3*Z*(T^3*Z^2) := by gcongr
    _ = (M*Z*T)^3 := by ring
    _ ≤ (M*Z*T)^3*(triWeight S X Y^3*D^2) :=
      le_mul_of_one_le_right (by positivity) (three_product S X Y hd)
    _ = _ := by ring

theorem mass_trivial (U V : ℝ) (C Z : ℕ) (x y z w : Ray) :
    rayMass U V C Z x y z w ≤ (C:ℝ)*Z := by
  exact (sum_le_sum (s:=Icc 1 C) (fun j _ => rayDrift_le Z
    (tiltGap U V (grid C j) x y z w))).trans_eq (by simp [Nat.card_Icc,nsmul_eq_mul])

theorem FourRays.envelope {x y z w : Ray} {U V T : ℝ} {C Z : ℕ}
    (h : FourRays U V x y z w) (hC : 1 ≤ C) (hZ : 1 ≤ Z) (ht : 0 ≤ T)
    (ha : (65536*U^4*V^2)^2 ≤ T^3*(Z:ℝ)^2) :
    rayMass U V C Z x y z w ≤ Z + C*(Z:ℝ)*triShell (x+y) (x-y) (z-w) +
      3*(1+Real.log C)*C*Z*T*triWeight (x+y) (x-y) (z-w) := by
  have hlog := Real.log_nonneg (by exact_mod_cast hC : (1:ℝ) ≤ C)
  have hz : (0:ℝ)<Z := by positivity
  have hw := triWeight_nn (x+y) (x-y) (z-w)
  have hs := triShell_nn (x+y) (x-y) (z-w)
  have htr := mass_trivial U V C Z x y z w
  by_cases hd : triArea (x+y) (x-y) (z-w) = 0
  · have hs1 : 1 ≤ triShell (x+y) (x-y) (z-w) := by
      unfold triArea at hd
      simp only [mul_eq_zero] at hd
      unfold triShell paraWeight
      rcases hd with (h1|h1)|h1 <;> rw [ite_eq_left h1] <;> split_ifs <;> norm_num
    exact htr.trans ((le_mul_of_one_le_right (by positivity) hs1).trans
      ((le_add_of_nonneg_left hz.le).trans (le_add_of_nonneg_right (by positivity))))
  refine le_trans ?_ (add_le_add (le_add_of_nonneg_right (mul_nonneg (by positivity) hs)) le_rfl)
  rw [←sub_le_iff_le_add']
  refine interp_weight (A:=65536*U^4*V^2) hd (by positivity) ht hz ha ?_ ?_
  · have hh : 1 ≤ 3*(1+Real.log C) := by linarith
    exact ((sub_le_self _ hz.le).trans htr).trans ((le_mul_of_one_le_left
      (by positivity : 0 ≤ (C:ℝ)*Z) hh).trans_eq (by ring))
  exact sub_le_iff_le_add'.mpr (h.mass hC hd Z)

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- RayLines2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


def rayNorm (x : Ray) := max x.1.natAbs x.2.natAbs
def axisBox (M : ℕ) := Icc (-(M:ℤ)) (M:ℤ)
def raySquare (M : ℕ) := axisBox M ×ˢ axisBox M
def rayClass (M : ℕ) := (raySquare M).filter (fun x => rayNorm x = M)
def scaleRay (k : ℤ) (x : Ray) : Ray := (k*x.1,k*x.2)
def primitiveRay (x : Ray) : Prop := ∃ a b : ℤ, a*x.1 + b*x.2 = 1

theorem axisBox_mem {n : ℤ} {M : ℕ} : n ∈ axisBox M ↔ n.natAbs ≤ M := by
  rw [axisBox,mem_Icc];omega

theorem axisBox_card (M : ℕ) : (axisBox M).card = 2*M+1 := by
  rw [axisBox,Int.card_Icc];omega

theorem raySquare_mem {x : Ray} {M : ℕ} : x ∈ raySquare M ↔ rayNorm x ≤ M := by
  rw [raySquare,mem_product,axisBox_mem,axisBox_mem,rayNorm,max_le_iff]

theorem rayNorm_zero {x : Ray} : rayNorm x = 0 ↔ x = 0 := by
  rw [rayNorm,Nat.max_eq_zero_iff,Int.natAbs_eq_zero,Int.natAbs_eq_zero]
  change x.1 = (0:Ray).1 ∧ x.2 = (0:Ray).2 ↔ x = 0
  rw [← Prod.ext_iff]

theorem rayClass_card {M : ℕ} (hM : 1≤M) : (rayClass M).card = 8*M := by
  have hs : raySquare (M-1) ⊆ raySquare M :=
    fun _ h => raySquare_mem.mpr ((raySquare_mem.mp h).trans (Nat.sub_le M 1))
  have he : rayClass M = raySquare M \ raySquare (M-1) := by
    apply Finset.ext
    intro i
    rw [Finset.mem_sdiff,rayClass,mem_filter,raySquare_mem,raySquare_mem]
    omega
  rw [he,card_sdiff_of_subset hs]
  simp only [raySquare,card_product,axisBox_card]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hM
  rw [hk,show 1+k-1=k by omega]
  exact Nat.sub_eq_of_eq_add (by ring)

theorem scale_norm (k : ℤ) (x : Ray) : rayNorm (scaleRay k x) = k.natAbs*rayNorm x := by
  simp only [scaleRay,rayNorm,Int.natAbs_mul,mul_max_of_nonneg _ _ (Nat.zero_le _)]

theorem decompose_ray {x : Ray} (hx : x ≠ 0) :
    ∃ (q : ℕ) (v : Ray), 0 < q ∧ primitiveRay v ∧ x=scaleRay q v ∧
      rayNorm x=q*rayNorm v := by
  let q := x.1.gcd x.2
  have hq : 0<q := by
    rcases eq_or_ne x.1 0 with h|h
    · exact Int.gcd_pos_of_ne_zero_right _ (fun h2 => hx (Prod.ext h h2))
    exact Int.gcd_pos_of_ne_zero_left _ h
  obtain ⟨u,hu⟩ := Int.gcd_dvd_left x.1 x.2
  obtain ⟨v,hv⟩ := Int.gcd_dvd_right x.1 x.2
  have he : x=scaleRay q (u,v) := Prod.ext hu hv
  refine ⟨q,(u,v),hq,⟨x.1.gcdA x.2,x.1.gcdB x.2,?_⟩,he,?_⟩
  · apply mul_left_cancel₀ (by positivity : (q:ℤ) ≠ 0)
    have h : (q:ℤ)=x.1*(x.1.gcdA x.2)+x.2*(x.1.gcdB x.2) := Int.gcd_eq_gcd_ab _ _
    change x.1=(q:ℤ)*u at hu
    change x.2=(q:ℤ)*v at hv
    dsimp only
    linarith only [h,congrArg (fun t => t*(x.1.gcdA x.2)) hu,
      congrArg (fun t => t*(x.1.gcdB x.2)) hv]
  rw [he,scale_norm,Int.natAbs_natCast]

theorem primitive_nonzero {x : Ray} (h : primitiveRay x) : 1 ≤ rayNorm x := by
  by_contra! h1
  have h0 := rayNorm_zero.mp (by omega : rayNorm x = 0)
  subst x
  obtain ⟨a,b,h⟩ := h
  simp at h

theorem wedge_parallel {x y : Ray} (h : primitiveRay x) (hd : wedge x y=0) :
    ∃ n : ℤ, y=scaleRay n x := by
  obtain ⟨a,b,he⟩ := h
  unfold wedge at hd
  refine ⟨a*y.1+b*y.2,Prod.ext ?_ ?_⟩
  · change y.1=(a*y.1+b*y.2)*x.1
    linarith only [congrArg (fun t => t*y.1) he,congrArg (fun t => b*t) hd]
  change y.2=(a*y.1+b*y.2)*x.2
  linarith only [congrArg (fun t => t*y.2) he,congrArg (fun t => a*t) hd]

theorem rayStripe_count {M : ℕ} {x : Ray} (hx : primitiveRay x) (d : ℤ) :
    (((raySquare M).filter (fun y => wedge x y=d)).card:ℝ)*rayNorm x ≤
      4*(M:ℝ)+rayNorm x := by
  let S := (raySquare M).filter (fun y => wedge x y=d)
  rcases S.eq_empty_or_nonempty with h|h
  · rw [show (raySquare M).filter (fun y => wedge x y=d) = ∅ from h,card_empty,Nat.cast_zero,
      zero_mul];positivity
  obtain ⟨v,hv⟩ := h
  let T := axisBox (2*M/rayNorm x)
  have hs : S ⊆ T.image (fun k => v+scaleRay k x) := by
    intro y hy
    obtain ⟨hy,hdy⟩ := mem_filter.mp hy
    obtain ⟨hv,hdv⟩ := mem_filter.mp hv
    have he : wedge x (y-v)=0 := by
      unfold wedge at *
      rw [Prod.fst_sub,Prod.snd_sub]
      linarith only [hdy,hdv]
    obtain ⟨n,hn⟩ := wedge_parallel hx he
    refine mem_image.mpr ⟨n,axisBox_mem.mpr ?_,by rw [←hn];abel⟩
    rw [Nat.le_div_iff_mul_le (primitive_nonzero hx),←scale_norm,←hn]
    obtain ⟨h1,h2⟩ := max_le_iff.mp (raySquare_mem.mp hy)
    obtain ⟨h3,h4⟩ := max_le_iff.mp (raySquare_mem.mp hv)
    rw [rayNorm,Prod.fst_sub,Prod.snd_sub,max_le_iff]
    exact ⟨(Int.natAbs_sub_le _ _).trans (by omega),(Int.natAbs_sub_le _ _).trans (by omega)⟩
  have h1 := (card_le_card hs).trans card_image_le
  rw [show T.card=2*(2*M/rayNorm x)+1 from axisBox_card _] at h1
  have h2 := Nat.div_mul_le_self (2*M) (rayNorm x)
  change (S.card:ℝ)*rayNorm x ≤ _
  exact_mod_cast (show S.card*rayNorm x ≤ 4*M+rayNorm x from
    (Nat.mul_le_mul_right _ h1).trans (by nlinarith only [h2]))

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- RayEnergy2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


theorem wedge_cap {M : ℕ} {x y : Ray} (hx : x ∈ raySquare M) (hy : y ∈ raySquare M) :
    (wedge x y).natAbs ≤ 2*M^2 := by
  obtain ⟨h1,h2⟩ := max_le_iff.mp (raySquare_mem.mp hx)
  obtain ⟨h3,h4⟩ := max_le_iff.mp (raySquare_mem.mp hy)
  unfold wedge
  refine (Int.natAbs_sub_le _ _).trans ?_
  rw [Int.natAbs_mul,Int.natAbs_mul]
  exact (add_le_add (Nat.mul_le_mul h1 h4) (Nat.mul_le_mul h2 h3)).trans_eq (by ring)

theorem wedge_fiber {M : ℕ} {x : Ray} (hx : primitiveRay x) (hm : x ∈ raySquare M)
    (d : ℕ) :
    (((raySquare M).filter (fun y => (wedge x y).natAbs=d)).card:ℝ)*rayNorm x ≤
      10*(M:ℝ) := by
  let S := fun i : ℤ => (raySquare M).filter (fun y => wedge x y=i)
  have hs : (raySquare M).filter (fun y => (wedge x y).natAbs=d) ⊆ S d ∪ S (-(d:ℤ)) := by
    intro y hy
    obtain ⟨h1,h2⟩ := mem_filter.mp hy
    rcases (show wedge x y = d ∨ wedge x y = -(d:ℤ) by omega) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨h1,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨h1,h⟩)
  have hc := (card_le_card hs).trans (card_union_le _ _)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)).trans ?_
  rw [Nat.cast_add,add_mul]
  exact (add_le_add (rayStripe_count (M:=M) hx d) (rayStripe_count hx (-d))).trans
    (by linarith only [show (rayNorm x:ℝ) ≤ M by exact_mod_cast raySquare_mem.mp hm])

def rayLog (M : ℕ) := 1+Real.log (2*(M:ℝ)^2)

theorem rayLog_ge {M : ℕ} (h : 1≤M) : 1+Real.log M ≤ rayLog M := by
  have h1 : (1:ℝ) ≤ M := by exact_mod_cast h
  exact add_le_add le_rfl (Real.log_le_log (by positivity) (by nlinarith))

theorem primitive_row {M : ℕ} {x : Ray} (hM : 1≤M) (hx : primitiveRay x)
    (hm : x ∈ raySquare M) :
    (∑ y ∈ raySquare M, lineWeight x y)*rayNorm x ≤ 10*(M:ℝ)*rayLog M := by
  let D := 2*M^2
  have h1 : 1 ≤ D := by unfold D;exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hg : ∀ y ∈ raySquare M, (wedge x y).natAbs ∈ Icc 0 D :=
    fun _ hy => mem_Icc.mpr ⟨Nat.zero_le _,wedge_cap hm hy⟩
  rw [←sum_fiberwise_of_maps_to hg (lineWeight x),sum_mul]
  have hr : ∑ d ∈ Icc 0 D, 1/(d:ℝ) ≤ rayLog M := by
    rw [Icc_eq_cons_Ioc (Nat.zero_le D),sum_cons,Nat.cast_zero,div_zero,zero_add,
      show Ioc 0 D=Icc 1 D by ext i;simp only [mem_Ioc,mem_Icc];omega]
    simpa [D,rayLog] using sum_Icc_inv_le D h1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun d _ => ?_
  let T := (raySquare M).filter (fun y => (wedge x y).natAbs=d)
  have he : (∑ y ∈ T,lineWeight x y) = ∑ _ ∈ T, 1/(d:ℝ) := by
    refine sum_congr rfl fun y hy => ?_
    rw [lineWeight,←(mem_filter.mp hy).2,Nat.cast_natAbs,Int.cast_abs]
  rw [he,sum_const,nsmul_eq_mul,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (wedge_fiber hx hm d) (by positivity)

theorem line_row {M : ℕ} (hM : 1≤M) {x : Ray} (hm : x ∈ raySquare M) :
    (∑ y ∈ raySquare M, lineWeight x y) ≤ 10*(M:ℝ)*rayLog M*(1/(rayNorm x:ℝ)) := by
  by_cases hx : x=0
  · subst x
    simp [lineWeight,wedge,rayNorm]
  obtain ⟨q,v,hq,hv,he,hn⟩ := decompose_ray hx
  have hm' : v ∈ raySquare M := raySquare_mem.mpr
    ((Nat.le_mul_of_pos_left _ hq).trans (hn.ge.trans (raySquare_mem.mp hm)))
  have hnorm : (0:ℝ)<rayNorm x := by exact_mod_cast
    (Nat.pos_of_ne_zero (mt rayNorm_zero.mp hx))
  rw [←mul_div_assoc,mul_one,le_div_iff₀ hnorm]
  refine le_trans (le_of_eq ?_) (primitive_row hM hv hm')
  rw [sum_mul,sum_mul]
  apply sum_congr rfl
  intro y _
  have hd : wedge x y=(q:ℤ)*wedge v y := by rw [he];unfold scaleRay wedge;dsimp;ring
  rw [lineWeight,lineWeight,hd,hn,Int.cast_mul,Int.cast_natCast,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg q),Nat.cast_mul]
  rw [←div_div]
  have hq0 : (0:ℝ)<q := by positivity
  rw [div_right_comm,←mul_assoc,div_mul_cancel₀ _ hq0.ne']

def punctured (M : ℕ) := (raySquare M).erase 0

theorem raySquare_inv2 {M : ℕ} (hM : 1≤M) :
    (∑ x ∈ punctured M, (1/(rayNorm x:ℝ))^2) ≤ 8*rayLog M := by
  have h : ∀ x ∈ punctured M, rayNorm x ∈ Icc 1 M := by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_erase.mp hx
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero (mt rayNorm_zero.mp h1),raySquare_mem.mp h2⟩
  rw [←sum_fiberwise_of_maps_to h (fun x => (1/(rayNorm x:ℝ))^2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((sum_Icc_inv_le _ hM).trans (rayLog_ge hM))
    (by norm_num : (0:ℝ)≤8))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hd1,hd2⟩ := mem_Icc.mp hd
  let S := (punctured M).filter (fun x => rayNorm x=d)
  have hs : S ⊆ rayClass d := fun x hx => mem_filter.mpr
    ⟨raySquare_mem.mpr (mem_filter.mp hx).2.le,(mem_filter.mp hx).2⟩
  have he : (∑ x ∈ S,(1/(rayNorm x:ℝ))^2) = ∑ _ ∈ S, (1/(d:ℝ))^2 :=
    sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  rw [he,sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (sq_nonneg _)).trans_eq ?_
  rw [rayClass_card hd1,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

theorem raySquare_energy {M : ℕ} (hM : 1≤M) :
    (∑ x ∈ raySquare M, (∑ y ∈ raySquare M,lineWeight x y)^2) ≤
      800*(M:ℝ)^2*(rayLog M)^3 := by
  rw [←sum_erase (raySquare M) (a:=0) (f:=fun x => (∑ y ∈ raySquare M,lineWeight x y)^2)
    (by simp [lineWeight,wedge])]
  calc
    _ ≤ ∑ x ∈ punctured M,(10*(M:ℝ)*rayLog M)^2*(1/(rayNorm x:ℝ))^2 := by
      refine sum_le_sum fun x hx => ?_
      rw [←mul_pow]
      exact pow_le_pow_left₀ (sum_nonneg fun _ _ => by unfold lineWeight;positivity)
        (line_row hM (mem_erase.mp hx).2) _
    _ ≤ (10*(M:ℝ)*rayLog M)^2*(8*rayLog M) := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (raySquare_inv2 hM) (sq_nonneg _)
    _ = _ := by ring


def spoke (M : ℕ) (v : Ray) :=
  (axisBox (M/rayNorm v)).image (fun k => scaleRay k v)

theorem spoke_mem {M : ℕ} {v x : Ray} (hv : primitiveRay v) (hx : x ∈ raySquare M)
    (h : wedge v x=0) : x ∈ spoke M v := by
  obtain ⟨k,rfl⟩ := wedge_parallel hv h
  refine mem_image.mpr ⟨k,axisBox_mem.mpr ?_,rfl⟩
  rw [Nat.le_div_iff_mul_le (primitive_nonzero hv),←scale_norm]
  exact raySquare_mem.mp hx

theorem spoke_cover {M : ℕ} (hM : 1≤M) {x y : Ray} (hx : x ∈ raySquare M)
    (hy : y ∈ raySquare M) (hd : wedge x y=0) :
    ∃ v ∈ punctured M, x ∈ spoke M v ∧ y ∈ spoke M v := by
  have key (x y : Ray) (hx : x ∈ raySquare M) (hy : y ∈ raySquare M)
      (hd : wedge x y=0) (hne : x≠0) :
      ∃ v ∈ punctured M, x ∈ spoke M v ∧ y ∈ spoke M v := by
    obtain ⟨q,v,hq,hv,he,hn⟩ := decompose_ray hne
    have hm : v ∈ raySquare M := raySquare_mem.mpr
      ((Nat.le_mul_of_pos_left _ hq).trans (hn.ge.trans (raySquare_mem.mp hx)))
    have hv0 := primitive_nonzero hv
    refine ⟨v,mem_erase.mpr ⟨fun h => (show rayNorm v ≠0 by omega)
      (rayNorm_zero.mpr h),hm⟩,spoke_mem hv hx ?_,spoke_mem hv hy ?_⟩
    · rw [he];unfold scaleRay wedge;dsimp;ring
    apply mul_left_cancel₀ (by positivity : (q:ℤ) ≠ 0)
    rw [he] at hd
    unfold scaleRay wedge at hd
    dsimp only at hd
    unfold wedge;linarith only [hd]
  rcases eq_or_ne x 0 with hx0|hx0
  swap
  · exact key x y hx hy hd hx0
  rcases eq_or_ne y 0 with hy0|hy0
  · subst x;subst y
    have hv : primitiveRay (1,0) := ⟨1,0,by norm_num⟩
    exact ⟨(1,0),mem_erase.mpr ⟨by simp,raySquare_mem.mpr (by simpa [rayNorm] using hM)⟩,
      spoke_mem hv hx (by simp [wedge]),spoke_mem hv hy (by simp [wedge])⟩
  obtain ⟨v,hv,h1,h2⟩ := key y x hy hx (by unfold wedge at *;linarith only [hd]) hy0
  exact ⟨v,hv,h2,h1⟩

theorem spoke_card {M : ℕ} {v : Ray} (hv : v ∈ punctured M) :
    ((spoke M v).card : ℝ) ≤ 3*(M:ℝ)*(1/(rayNorm v:ℝ)) := by
  obtain ⟨hv0,hvm⟩ := mem_erase.mp hv
  have h1 := Nat.pos_of_ne_zero (mt rayNorm_zero.mp hv0)
  have h2 := raySquare_mem.mp hvm
  have hn : (0:ℝ) < rayNorm v := by positivity
  rw [←mul_div_assoc,mul_one,le_div_iff₀ hn]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_image_le) hn.le).trans ?_
  rw [axisBox_card]
  have h3 := Nat.div_mul_le_self M (rayNorm v)
  exact_mod_cast (show (2*(M/rayNorm v)+1)*rayNorm v ≤ 3*M by nlinarith only [h2,h3])

theorem raySquare_parallel {M : ℕ} (hM : 1≤M) :
    (∑ x ∈ raySquare M, ∑ y ∈ raySquare M, paraWeight x y) ≤ 72*(M:ℝ)^2*rayLog M := by
  let S := ((raySquare M) ×ˢ (raySquare M)).filter (fun p => wedge p.1 p.2=0)
  let Z := fun v => spoke M v ×ˢ spoke M v
  have hs : S ⊆ (punctured M).biUnion Z := by
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨v,hv,h1,h2⟩ := spoke_cover hM hx hy he
    exact mem_biUnion.mpr ⟨v,hv,mem_product.mpr ⟨h1,h2⟩⟩
  have he : (∑ x ∈ raySquare M, ∑ y ∈ raySquare M, paraWeight x y) = S.card := by
    rw [←sum_product']
    simp [S,paraWeight]
  rw [he]
  refine (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ v ∈ punctured M,(3*(M:ℝ))^2*(1/(rayNorm v:ℝ))^2 := by
      refine sum_le_sum fun v hv => ?_
      rw [show Z v=spoke M v ×ˢ spoke M v by rfl,card_product,Nat.cast_mul,←pow_two,←mul_pow]
      exact pow_le_pow_left₀ (by positivity) (spoke_card hv) _
    _ ≤ (3*(M:ℝ))^2*(8*rayLog M) := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (raySquare_inv2 hM) (sq_nonneg _)
    _ = _ := by ring

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- RayTriple2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


abbrev Ray3 := Ray × Ray × Ray
abbrev Ray4 := (Ray × Ray) × (Ray × Ray)
def rayTriples (S : Finset Ray) := S ×ˢ S ×ˢ S
def rayQuads (S : Finset Ray) :=
  ((S ×ˢ S) ×ˢ (S ×ˢ S)).filter (fun t => t.1.1+t.1.2=t.2.1+t.2.2)
def raysOf (t : Ray4) : Ray3 := (t.1.1+t.1.2,t.1.1-t.1.2,t.2.1-t.2.2)

theorem wedge_neg (x y : Ray) : wedge x y = -wedge y x := by unfold wedge;ring

theorem weight_symm (x y : Ray) : lineWeight x y=lineWeight y x := by
  rw [lineWeight,lineWeight,wedge_neg,Int.cast_neg,abs_neg]

theorem triMass (S : Finset Ray) :
    ∑ x ∈ rayTriples S, triWeight x.1 x.2.1 x.2.2 =
      3*∑ x ∈ S,(∑ y ∈ S,lineWeight x y)^2 := by
  let F := lineWeight
  let u := ∑ x ∈ S,(∑ y ∈ S,F x y)^2
  have hs : (∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, F x y * F x z) = u := by
    apply sum_congr rfl
    intro i _
    rw [sq,sum_mul_sum]
  have ht : (∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, F x y * F y z) = u := by
    rw [sum_comm]
    refine Eq.trans ?_ hs
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      sum_congr rfl fun k _ => by rw [show F j i=F i j from weight_symm j i]
  have hr : (∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, F x z * F y z) = u := by
    refine Eq.trans ?_ ht
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
      by rw [show F k j=F j k from weight_symm k j]
  simp only [rayTriples,sum_product,triWeight,sum_add_distrib]
  change (∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, F x y * F x z) +
    (∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, F x y * F y z) +
    (∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, F x z * F y z) = 3*u
  rw [hs,ht,hr];ring

theorem triSingular (S : Finset Ray) :
    ∑ x ∈ rayTriples S, triShell x.1 x.2.1 x.2.2 =
      3*S.card*∑ x ∈ S,∑ y ∈ S,paraWeight x y := by
  simp only [rayTriples,sum_product,triShell,sum_add_distrib,sum_const,nsmul_eq_mul,
    ←mul_sum]
  ring

def RayCover (S B : Finset Ray) (M : ℕ) : Prop :=
  B ⊆ raySquare M ∧ ∀ x ∈ S, ∀ y ∈ S, x+y ∈ B ∧ x-y ∈ B

theorem raysInj (S : Finset Ray) : Set.InjOn raysOf ↑(rayQuads S) := by
  rintro ⟨⟨x,y⟩,z,w⟩ ht ⟨⟨x',y'⟩,z',w'⟩ ht' he
  have h := (mem_filter.mp ht).2
  have h' := (mem_filter.mp ht').2
  simp only [raysOf,Prod.mk.injEq] at he
  have hr {i j i' j' : Ray} (hs : i+j=i'+j') (hd : i-j=i'-j') : i=i' ∧ j=j' := by
    have h1 := congrArg Prod.fst hs
    have h2 := congrArg Prod.snd hs
    have h3 := congrArg Prod.fst hd
    have h4 := congrArg Prod.snd hd
    simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at h1 h2 h3 h4
    exact ⟨Prod.ext (by omega) (by omega),Prod.ext (by omega) (by omega)⟩
  obtain ⟨hx,hy⟩ := hr he.1 he.2.1
  obtain ⟨hz,hw⟩ := hr (h.symm.trans (he.1.trans h')) he.2.2
  dsimp only at hz hw
  simp [hx,hy,hz,hw]

theorem raysImage {S B : Finset Ray} {M : ℕ} (hc : RayCover S B M) :
    (rayQuads S).image raysOf ⊆ rayTriples B := by
  intro p hp
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
  obtain ⟨h,_⟩ := mem_filter.mp ht
  obtain ⟨h1,h2⟩ := mem_product.mp h
  obtain ⟨h3,h4⟩ := mem_product.mp h1
  obtain ⟨h5,h6⟩ := mem_product.mp h2
  obtain ⟨h7,h8⟩ := hc.2 _ h3 _ h4
  exact mem_product.mpr ⟨h7,mem_product.mpr ⟨h8,(hc.2 _ h5 _ h6).2⟩⟩

theorem triple_inverse {M : ℕ} {B : Finset Ray} (hM : 1≤M) (hb : B ⊆ raySquare M) :
    ∑ x ∈ rayTriples B, triWeight x.1 x.2.1 x.2.2 ≤
      2400*(M:ℝ)^2*(rayLog M)^3 := by
  have hs : rayTriples B ⊆ rayTriples (raySquare M) :=
    product_subset_product hb (product_subset_product hb hb)
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => triWeight_nn _ _ _)).trans ?_
  rw [triMass]
  linarith only [raySquare_energy hM]

theorem triple_singular {M : ℕ} {B : Finset Ray} (hM : 1≤M) (hb : B ⊆ raySquare M) :
    ∑ x ∈ rayTriples B, triShell x.1 x.2.1 x.2.2 ≤
      216*B.card*(M:ℝ)^2*rayLog M := by
  rw [triSingular]
  have h : (∑ x ∈ B,∑ y ∈ B,paraWeight x y) ≤
      ∑ x ∈ raySquare M,∑ y ∈ raySquare M,paraWeight x y := by
    rw [←sum_product',←sum_product']
    exact sum_le_sum_of_subset_of_nonneg (product_subset_product hb hb)
      (fun _ _ _ => by unfold paraWeight;split <;> norm_num)
  exact (mul_le_mul_of_nonneg_left (h.trans (raySquare_parallel hM)) (by positivity)).trans_eq
    (by ring)


def rayBudget (M C Z : ℕ) (T : ℝ) (b : ℕ) :=
  (b:ℝ)^3*Z + C*(Z:ℝ)*(216*b*(M:ℝ)^2*rayLog M) +
    3*(1+Real.log C)*C*Z*T*(2400*(M:ℝ)^2*(rayLog M)^3)

theorem quad_mass {S B : Finset Ray} {M C Z : ℕ} {U V T : ℝ}
    (hM : 1 ≤ M) (hC : 1≤C) (hZ : 1≤Z) (hc : RayCover S B M)
    (hb : ∀ x ∈ S, RayBox U V x) (ht : 0 ≤ T)
    (ha : (65536*U^4*V^2)^2 ≤ T^3*(Z:ℝ)^2) :
    (∑ t ∈ rayQuads S, rayMass U V C Z t.1.1 t.1.2 t.2.1 t.2.2) ≤
      rayBudget M C Z T B.card := by
  let D := 3*(1+Real.log C)*C*Z*T
  let F := fun r:Ray3 => (Z:ℝ)+C*(Z:ℝ)*triShell r.1 r.2.1 r.2.2 + D*triWeight r.1 r.2.1 r.2.2
  have hD : 0 ≤ D := by
    have hlog := Real.log_nonneg (by exact_mod_cast hC : (1:ℝ) ≤ C)
    unfold D;positivity
  have hF (r : Ray3) : 0 ≤ F r := add_nonneg
    (add_nonneg (by positivity) (mul_nonneg (by positivity) (triShell_nn _ _ _)))
    (mul_nonneg hD (triWeight_nn _ _ _))
  calc
    _ ≤ ∑ t ∈ rayQuads S,F (raysOf t) := by
      refine sum_le_sum fun t ht' => ?_
      obtain ⟨h,he⟩ := mem_filter.mp ht'
      obtain ⟨h1,h2⟩ := mem_product.mp h
      obtain ⟨h3,h4⟩ := mem_product.mp h1
      obtain ⟨h5,h6⟩ := mem_product.mp h2
      exact (FourRays.mk (hb _ h3) (hb _ h4) (hb _ h5) (hb _ h6) he).envelope hC hZ ht ha
    _ = ∑ r ∈ (rayQuads S).image raysOf,F r := (sum_image (raysInj S)).symm
    _ ≤ ∑ r ∈ rayTriples B,F r := sum_le_sum_of_subset_of_nonneg (raysImage hc)
      (fun r _ _ => hF r)
    _ ≤ _ := by
      have hcard : (rayTriples B).card = B.card^3 := by
        rw [rayTriples,card_product,card_product];ring
      unfold F rayBudget
      rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,hcard,Nat.cast_pow,
        ←mul_sum,←mul_sum]
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (triple_singular hM hc.1) (by positivity)))
        (mul_le_mul_of_nonneg_left (triple_inverse hM hc.1) hD)

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- RayHorizontal3 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


def hRay (α β : ℝ) (x : Ray) :=
  e ((x.1:ℝ)*α + x.2*β)

theorem hRay_mul (α β : ℝ) (x y : Ray) : hRay α β x * hRay α β y=hRay α β (x+y) := by
  unfold hRay
  rw [←e_add,Prod.fst_add,Prod.snd_add,Int.cast_add,Int.cast_add]
  congr 1;ring

def noWrap (q r : ℕ) (x : Ray) : Prop := 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1.natAbs<q ∧ x.2.natAbs<r

theorem hRay_grid {q r : ℕ} {x : Ray} (hx : noWrap q r x) (j k : ℕ) :
    hRay (grid q j) (grid r k) x = ph q x.1.natAbs j * ph r x.2.natAbs k := by
  rw [hRay,e_add,ph,ph,Nat.cast_natAbs,Nat.cast_natAbs,abs_of_nonneg hx.1,abs_of_nonneg hx.2.1]

theorem hRay_pair {q r : ℕ} {x y : Ray} (hx : noWrap q r x) (hy : noWrap q r y) :
    (∑ j ∈ range q, ∑ k ∈ range r,
      hRay (grid q j) (grid r k) x * star (hRay (grid q j) (grid r k) y)) =
      if x=y then (q:ℂ)*r else 0 := by
  have he : x=y ↔ x.1.natAbs=y.1.natAbs ∧ x.2.natAbs=y.2.natAbs := by
    rw [Prod.ext_iff]
    obtain ⟨h1,h2,_⟩ := hx
    obtain ⟨h3,h4,_⟩ := hy
    omega
  have h1 := ph_pair q x.1.natAbs y.1.natAbs hx.2.2.1 hy.2.2.1
  have h2 := ph_pair r x.2.natAbs y.2.natAbs hx.2.2.2 hy.2.2.2
  rw [ite_congr (propext he) (fun _ => rfl) (fun _ => rfl),show (if x.1.natAbs=y.1.natAbs ∧ x.2.natAbs=y.2.natAbs
      then (q:ℂ)*r else 0) =
    (if x.1.natAbs=y.1.natAbs then (q:ℂ) else 0)*(if x.2.natAbs=y.2.natAbs then (r:ℂ) else 0)
      by by_cases hq : x.1.natAbs=y.1.natAbs <;> by_cases hr : x.2.natAbs=y.2.natAbs <;> simp [hq,hr],←h1,←h2,sum_mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [hRay_grid hx,hRay_grid hy,star_mul]
  ring

def rayProd4 (f : Ray → ℂ) (t : Ray4) :=
  (f t.1.1*f t.1.2)*star (f t.2.1*f t.2.2)

theorem prod4_factor (f g : Ray → ℂ) (t : Ray4) :
    rayProd4 (fun x => f x*g x) t = rayProd4 f t * rayProd4 g t := by
  simp only [rayProd4,star_mul]
  ring

theorem prod4_sum (S : Finset Ray) (f : Ray → ℂ) :
    ‖∑ x ∈ S,f x‖^4 =
      (∑ t ∈ (S ×ˢ S) ×ˢ (S ×ˢ S),rayProd4 f t).re := by
  have he (z : ℂ) : ‖z‖^4 = ((z*z)*star (z*z)).re := by
    rw [show ‖z‖^4=‖z*z‖^2 by rw [norm_mul];ring,Complex.sq_norm]
    change _ = ((z*z) * (starRingEnd ℂ) (z*z)).re
    rw [Complex.mul_conj,Complex.ofReal_re]
  have h2 : (∑ x ∈ S,f x)*(∑ x ∈ S,f x)=∑ p ∈ S ×ˢ S,f p.1*f p.2 := by
    rw [sum_mul_sum,sum_product]
  rw [he,h2,star_sum,sum_mul_sum]
  congr 1
  exact (sum_product (s:=S ×ˢ S) (t:=S ×ˢ S) (f:=rayProd4 f)).symm

def aperture (S : Finset Ray) (f : Ray → ℂ) (α β : ℝ) :=
  ∑ x ∈ S,f x * hRay α β x

theorem horizontal_fourth {S : Finset Ray} {q r : ℕ} (f : Ray → ℂ)
    (h : ∀ x ∈ S, ∀ y ∈ S, noWrap q r (x+y)) :
    (∑ j ∈ range q, ∑ k ∈ range r, ‖aperture S f (grid q j) (grid r k)‖^4) =
      q*(r:ℝ)*(∑ t ∈ rayQuads S, rayProd4 f t).re := by
  unfold aperture
  simp_rw [prod4_sum,←Complex.re_sum]
  rw [←sum_product',sum_comm]
  have hb : (q:ℝ)*r*(∑ t ∈ rayQuads S, rayProd4 f t).re =
      ((q:ℂ)*r*(∑ t ∈ rayQuads S,rayProd4 f t)).re := by simp [Complex.mul_re]
  rw [hb,rayQuads,sum_filter,mul_sum]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨h1,h2⟩ := mem_product.mp ht
  obtain ⟨h3,h4⟩ := mem_product.mp h1
  obtain ⟨h5,h6⟩ := mem_product.mp h2
  have hh := hRay_pair (h _ h3 _ h4) (h _ h5 _ h6)
  rw [sum_product]
  simp_rw [prod4_factor,←mul_sum]
  have hg (j k : ℕ) : rayProd4 (hRay (grid q j) (grid r k)) t =
      hRay (grid q j) (grid r k) (t.1.1+t.1.2) *
      star (hRay (grid q j) (grid r k) (t.2.1+t.2.2)) := by
    rw [rayProd4,hRay_mul,hRay_mul]
  simp_rw [hg]
  rw [hh]
  split <;> ring


def rayColumn (U V c : ℝ) (b : Ray → ℂ) (d : ℕ) (x : Ray) :=
  b x * e (d*tilt U V c x)

theorem vertical_fourth (U V c : ℝ) (Z : ℕ) (b : Ray → ℂ) (t : Ray4) :
    ∑ d ∈ Icc 1 Z,rayProd4 (rayColumn U V c b d) t =
      rayProd4 b t * rayDrift Z (tiltGap U V c t.1.1 t.1.2 t.2.1 t.2.2) := by
  rw [rayDrift,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  unfold rayColumn
  rw [prod4_factor]
  congr 1
  rw [rayProd4,←e_add,←e_add,e_neg,←e_add]
  congr 1
  unfold tiltGap
  ring

theorem prod4_le {S : Finset Ray} {b : Ray → ℂ} {t : Ray4}
    (hb : ∀ x ∈ S, ‖b x‖ ≤ 1) (ht : t ∈ rayQuads S) : ‖rayProd4 b t‖ ≤ 1 := by
  obtain ⟨h,_⟩ := mem_filter.mp ht
  obtain ⟨h1,h2⟩ := mem_product.mp h
  obtain ⟨h3,h4⟩ := mem_product.mp h1
  obtain ⟨h5,h6⟩ := mem_product.mp h2
  rw [rayProd4,norm_mul,norm_star,norm_mul,norm_mul]
  exact (mul_le_mul (mul_le_mul (hb _ h3) (hb _ h4) (norm_nonneg _) zero_le_one)
    (mul_le_mul (hb _ h5) (hb _ h6) (norm_nonneg _) zero_le_one) (by positivity)
    (by positivity)).trans_eq (by norm_num)

theorem slab_fourth {S : Finset Ray} {q r : ℕ} {b : Ray → ℂ}
    (hb : ∀ x ∈ S, ‖b x‖ ≤ 1) (h : ∀ x ∈ S, ∀ y ∈ S, noWrap q r (x+y))
    (U V c : ℝ) (Z : ℕ) :
    (∑ d ∈ Icc 1 Z, ∑ j ∈ range q, ∑ k ∈ range r,
      ‖aperture S (rayColumn U V c b d) (grid q j) (grid r k)‖^4) ≤
      q*(r:ℝ)*∑ t ∈ rayQuads S, ‖rayDrift Z (tiltGap U V c t.1.1 t.1.2 t.2.1 t.2.2)‖ := by
  simp_rw [horizontal_fourth _ h]
  rw [←mul_sum,←Complex.re_sum,sum_comm]
  refine mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans
    ((norm_sum_le _ _).trans (sum_le_sum fun t ht => ?_))) (by positivity)
  rw [vertical_fourth,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (prod4_le hb ht)

def rayColumnMass (S : Finset Ray) (q r C Z : ℕ) (U V : ℝ) (b : ℕ → Ray → ℂ) :=
  ∑ i ∈ Icc 1 C, ∑ d ∈ Icc 1 Z, ∑ j ∈ range q, ∑ k ∈ range r,
    ‖aperture S (rayColumn U V (grid C i) (b i) d) (grid q j) (grid r k)‖^4

theorem discrete_fourth {S B : Finset Ray} {M C Z q r : ℕ} {U V T : ℝ}
    {b : ℕ → Ray → ℂ}
    (hM : 1 ≤ M) (hC : 1≤C) (hZ : 1≤Z) (hc : RayCover S B M)
    (hb : ∀ x ∈ S, RayBox U V x) (ht : 0 ≤ T)
    (ha : (65536*U^4*V^2)^2 ≤ T^3*(Z:ℝ)^2)
    (hb' : ∀ i ∈ Icc 1 C, ∀ x ∈ S, ‖b i x‖ ≤ 1)
    (h : ∀ x ∈ S, ∀ y ∈ S, noWrap q r (x+y)) :
    rayColumnMass S q r C Z U V b ≤ q*(r:ℝ)*rayBudget M C Z T B.card := by
  unfold rayColumnMass
  refine (sum_le_sum fun i hi => slab_fourth (hb' i hi) h U V (grid C i) Z).trans ?_
  rw [←mul_sum,sum_comm]
  exact mul_le_mul_of_nonneg_left (quad_mass hM hC hZ hc hb ht ha) (by positivity)

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- RayScale2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


theorem RayBox.in_square {x : Ray} {M : ℕ} {V : ℝ} (h : RayBox M V x) :
    0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 ≤ M ∧ x.2 ≤ V := by
  have h1 : (0:ℝ) ≤ x.1 := (by positivity : (0:ℝ) ≤ M/8).trans h.lo
  exact ⟨by exact_mod_cast h1,by exact_mod_cast h.bot,by exact_mod_cast h.hi,h.top⟩

theorem box_cover {S : Finset Ray} {M L : ℕ} (hb : ∀ x ∈ S, RayBox M L x) :
    RayCover S (raySquare (2*M)) (2*M) ∧
      ∀ x ∈ S, ∀ y ∈ S, noWrap (2*M+1) (2*L+1) (x+y) := by
  have hh (x : Ray) (hx : x ∈ S) (y : Ray) (hy : y ∈ S) :
      (x+y ∈ raySquare (2*M) ∧ x-y ∈ raySquare (2*M)) ∧
      noWrap (2*M+1) (2*L+1) (x+y) := by
    obtain ⟨h1,h2,h3,h4⟩ := (hb x hx).in_square
    obtain ⟨h5,h6,h7,h8⟩ := (hb y hy).in_square
    have h4' : x.2 ≤ L := by exact_mod_cast h4
    have h8' : y.2 ≤ L := by exact_mod_cast h8
    have hL : L ≤ M := by exact_mod_cast (hb x hx).hvu
    rw [raySquare_mem,raySquare_mem,rayNorm,rayNorm,noWrap]
    simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
    omega
  exact ⟨⟨Subset.refl _,fun i hi j hj => (hh i hi j hj).1⟩,
    fun i hi j hj => (hh i hi j hj).2⟩

def rayLogs (M C : ℕ) := 1+Real.log C + rayLog (2*M)

theorem rayBudget_scale {M C Z : ℕ} (hm : 1 ≤ M) (hc : M^2 ≤ C) :
    rayBudget (2*M) C Z (2048*(M:ℝ)^2) (raySquare (2*M)).card ≤
      60000000*C*Z*(M:ℝ)^4*(rayLogs M C)^4 := by
  have h1 : (1:ℝ) ≤ M := by exact_mod_cast hm
  have h2 : (M:ℝ)^2 ≤ C := by exact_mod_cast hc
  have h3 : (1:ℝ) ≤ C := (one_le_pow₀ h1).trans h2
  have h4 := Real.log_nonneg h3
  have h5 : 1 ≤ rayLog (2*M) := (le_add_of_nonneg_right
    (Real.log_nonneg (by exact_mod_cast (show 1≤2*M by omega) : (1:ℝ)≤(2*M:ℕ)))).trans
      (rayLog_ge (by omega))
  let B := rayLogs M C
  have hB : 1≤B := by unfold B rayLogs;linarith
  have hb : rayLog (2*M) ≤ B := le_add_of_nonneg_left (by positivity)
  have hbc : 1+Real.log C ≤ B := le_add_of_nonneg_right (by linarith)
  have hB0 := zero_lt_one.trans_le hB
  have h6 : ((raySquare (2*M)).card:ℝ) ≤ 25*(M:ℝ)^2 := by
    rw [raySquare,card_product,axisBox_card,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_one,Nat.cast_ofNat]
    exact (mul_le_mul (by linarith : 2*(2*(M:ℝ))+1 ≤ 5*M) (by linarith : 2*(2*(M:ℝ))+1 ≤ 5*M)
      (by positivity) (by positivity)).trans_eq (by ring)
  have hr0 := zero_lt_one.trans_le h5
  unfold rayBudget
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ ≤ (25*(M:ℝ)^2)^3*Z + C*(Z:ℝ)*(216*(25*(M:ℝ)^2)*(2*(M:ℝ))^2*B) +
      3*B*C*Z*(2048*(M:ℝ)^2)*(2400*(2*(M:ℝ))^2*B^3) := by gcongr
    _ = 15625*(M:ℝ)^2*Z*M^4 +
      21600*C*Z*(M:ℝ)^4*B +
      58982400*C*Z*(M:ℝ)^4*B^4 := by ring
    _ ≤ 15625*(C:ℝ)*Z*M^4*B^4 +
      21600*C*Z*(M:ℝ)^4*B^4 +
      58982400*C*Z*(M:ℝ)^4*B^4 := by
      apply add_le_add _ le_rfl
      apply add_le_add
      · exact le_trans (by gcongr) (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hB))
      · exact mul_le_mul_of_nonneg_left (le_self_pow₀ hB (by decide : 4≠(0:ℕ))) (by positivity)
    _ = 59019625*C*Z*(M:ℝ)^4*B^4 := by ring
    _ ≤ _ := by gcongr;norm_num

/-- A finite fourth moment for reciprocal pencils.  The coefficients may
vary arbitrarily with the angular variable i; no hypothesis of spacing in
the horizontal variables is made. -/
theorem reciprocal_pencil_fourth {S : Finset Ray} {M L C Z : ℕ}
    {b : ℕ → Ray → ℂ}
    (hM : 1 ≤ M) (hC : M^2 ≤ C) (hZ : 1≤Z) (hy : M*L^2 ≤ Z)
    (hb : ∀ x ∈ S, RayBox M L x) (hb' : ∀ i ∈ Icc 1 C, ∀ x ∈ S, ‖b i x‖ ≤ 1) :
    rayColumnMass S (2*M+1) (2*L+1) C Z M L b ≤
      ((2*M+1:ℕ):ℝ)*((2*L+1:ℕ):ℝ)*(60000000*C*Z*(M:ℝ)^4*(rayLogs M C)^4) := by
  obtain ⟨hcov,hwrap⟩ := box_cover hb
  have hc : 1 ≤ C := (one_le_pow₀ hM).trans hC
  have hz : (M:ℝ)*L^2 ≤ Z := by exact_mod_cast hy
  have ht : (65536*(M:ℝ)^4*L^2)^2 ≤ (2048*(M:ℝ)^2)^3*(Z:ℝ)^2 := by
    calc
      _ = (2048*(M:ℝ)^2)^3*((M:ℝ)*L^2)^2/2 := by ring
      _ ≤ (2048*(M:ℝ)^2)^3*((M:ℝ)*L^2)^2 := div_le_self (by positivity) (by norm_num)
      _ ≤ _ := by gcongr
  exact (discrete_fourth (by omega : 1≤2*M) hc hZ hcov hb (by positivity) ht hb' hwrap).trans
    (mul_le_mul_of_nonneg_left (rayBudget_scale hM hC) (by positivity))

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
