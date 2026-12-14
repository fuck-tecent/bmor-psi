import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.BendTube

/-!
# Averaged double endpoint off-diagonal estimate

For any W and any finite collection of balanced integer quadruples with
M/8 ≤ u ≤ M and 0 ≤ v ≤ M, excluding both permutations, count visits to
|Δ(v²/(u+cv))| ≤ 10^6 M/Z simultaneously at both endpoints of grid cells
[j/W,(j+1)/W].  The total is O(W M⁴/B log²(M) log(2M) log(2W)) with B
subject only to Zoom.  In particular Z=M^(57/20), B=M^(3/5) are allowed.
No assertion is made for unbalanced quadruples or a single point c.
-/

/- AxisNear -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Bow


def axis (S x z : Ray) := det (x-(S-x)) (z-(S-z))
def arm (S x : Ray) (c : ℝ) := baseLine c x - baseLine c (S-x)
def pair (S x : Ray) (c : ℝ) := baseLine c x * baseLine c (S-x)
def residue (S x z : Ray) (c : ℝ) :=
  (det S x)^2*pair S z c - (det S z)^2*pair S x c
def balance (S x z : Ray) (c : ℝ) :=
  bendDelta x (S-x) z (S-z) c * chord x (S-x) z (S-z) c

theorem base_add (S x : Ray) (c : ℝ) :
    baseLine c S=baseLine c x+baseLine c (S-x) := by
  simp only [baseLine,Prod.fst_sub,Prod.snd_sub,Int.cast_sub];ring

theorem base_det (S x : Ray) (c : ℝ) :
    det S x = baseLine c S*x.2-(S.2:ℝ)*baseLine c x := by
  rw [det_eq];unfold baseLine;ring

theorem axis_arm (S x z : Ray) (c : ℝ) :
    2*(det S z*arm S x c-det S x*arm S z c) = baseLine c S*axis S x z := by
  simp only [axis,arm,det_eq,baseLine,Prod.fst_sub,Prod.snd_sub,Int.cast_sub];ring

theorem pair_sq (S x : Ray) (c : ℝ) :
    4*pair S x c=(baseLine c S)^2-(arm S x c)^2 := by
  rw [base_add S x c];unfold pair arm;ring

theorem residue_sq (S x z : Ray) (c : ℝ) :
    8*residue S x z c =
      2*((det S x)^2-(det S z)^2)*(baseLine c S)^2 +
        baseLine c S*axis S x z*(det S z*arm S x c+det S x*arm S z c) := by
  rw [←axis_arm]
  unfold residue
  linarith only [congrArg (fun b => (det S x)^2*b) (pair_sq S z c),
    congrArg (fun b => (det S z)^2*b) (pair_sq S x c)]

theorem axis_tri (S x z : Ray) :
    (triArea S (x-(S-x)) (z-(S-z)):ℝ) = 4*det S x * det S z * axis S x z := by
  have he (x) : wedge S (x-(S-x)) = 2*wedge S x := by
    simp only [wedge,Prod.fst_sub,Prod.snd_sub];ring
  rw [triArea,he,he,axis,det,det,det];push_cast;ring

theorem balance_id {S x z : Ray} {c : ℝ}
    (hc : chordOpen x (S-x) z (S-z) c) :
    baseLine c S * balance S x z c=residue S x z c := by
  let A := baseLine c S
  let U := baseLine c x
  let V := baseLine c (S-x)
  let R := baseLine c z
  let T := baseLine c (S-z)
  have he : balance S x z c =
      (x.2:ℝ)^2*V*R*T+((S.2:ℝ)-x.2)^2*U*R*T-
      (z.2:ℝ)^2*U*V*T-((S.2:ℝ)-z.2)^2*U*V*R := by
    obtain ⟨h1,h2,h3,h4⟩ := hc
    simp only [balance,bendDelta,bend,chord,U,V,R,T,Prod.snd_sub,Int.cast_sub]
    field_simp
  have p1 : A = U+V := base_add S x c
  have p2 : A = R+T := base_add S z c
  have hv (u v b j : ℝ) (h : A=u+v) :
      A*(j^2*v+(b-j)^2*u) = (A*j-b*u)^2+b^2*u*v := by rw [h];ring
  rw [he,residue,base_det S x c,base_det S z c]
  change A*_=(A*x.2-(S.2:ℝ)*U)^2*(R*T)-(A*z.2-(S.2:ℝ)*R)^2*(U*V)
  linarith only [congrArg (fun t => t*(R*T)) (hv U V S.2 x.2 p1),
    congrArg (fun t => t*(U*V)) (hv R T S.2 z.2 p2)]

theorem balance_move {S x z : Ray} {c d : ℝ}
    (hc : chordOpen x (S-x) z (S-z) c) (hd : chordOpen x (S-x) z (S-z) d) :
    4*det S x*det S z*axis S x z*(d-c) =
      8*(baseLine c S*balance S x z d - baseLine d S*balance S x z c) := by
  have he := chord_transverse (show x+(S-x)=z+(S-z) by abel) hc hd
  rw [show x+(S-x)=S by abel,axis_tri] at he
  exact he

def Near (M Z : ℝ) (S x z : Ray) (c : ℝ) :=
  Z*|bendDelta x (S-x) z (S-z) c| ≤ 10^6*M

structure Box (M : ℝ) (S x z : Ray) : Prop where
  left : RayBox M M x
  right : RayBox M M (S-x)
  head : RayBox M M z
  tail : RayBox M M (S-z)
  xpos : 0 ≤ det S x
  zpos : 0 ≤ det S z

namespace Box

variable {M Z c d : ℝ} {S x z : Ray} (a : Box M S x z)
include a

theorem mid : 0< M := a.left.hv

theorem rays : FourRays M M x (S-x) z (S-z) :=
  ⟨a.left,a.right,a.head,a.tail,by abel⟩

theorem bounded (hc : 0≤ c) (hc' : c≤ 1) :
    chordOpen x (S-x) z (S-z) c ∧
    M/4≤ baseLine c S ∧ baseLine c S≤ 4*M ∧
    |arm S x c| ≤ 2*M ∧ |arm S z c| ≤ 2*M ∧
    M^2/64 ≤ pair S x c ∧ pair S x c ≤ 4*M^2 ∧
    M^2/64 ≤ pair S z c ∧ pair S z c ≤ 4*M^2 := by
  have hm := a.mid
  have low {y : Ray} (hy : RayBox M M y) : M/8 ≤ baseLine c y :=
    hy.lo.trans (le_add_of_nonneg_right (mul_nonneg hc hy.bot))
  have hx := low a.left
  have hy := low a.right
  have hz := low a.head
  have hw := low a.tail
  have hx' := (a.left.bound hc hc').2.1
  have hy' := (a.right.bound hc hc').2.1
  have hz' := (a.head.bound hc hc').2.1
  have hw' := (a.tail.bound hc hc').2.1
  have h0 := base_add S x c
  refine ⟨(a.rays.bounds hc hc').1,by linarith only [hx,hy,h0],
    by linarith only [hx',hy',h0],?_,?_,?_,?_,?_,?_⟩
  · unfold arm;exact abs_le.mpr ⟨by linarith only [hx,hy',hm],by linarith only [hx',hy,hm]⟩
  · unfold arm;exact abs_le.mpr ⟨by linarith only [hz,hw',hm],by linarith only [hz',hw,hm]⟩
  · unfold pair;linarith only [mul_le_mul hx hy (by positivity) (by linarith only [hx,hm])]
  · unfold pair;linarith only [mul_le_mul hx' hy' (by linarith only [hy,hm]) (by positivity)]
  · unfold pair;linarith only [mul_le_mul hz hw (by positivity) (by linarith only [hz,hm])]
  · unfold pair;linarith only [mul_le_mul hz' hw' (by linarith only [hw,hm]) (by positivity)]

theorem near_bound (hz : 1≤ Z) (hc : 0≤ c) (hc' : c≤ 1) (hn : Near M Z S x z c) :
    Z * |balance S x z c| ≤ 10^8*M^5 ∧ Z * |residue S x z c| ≤ 10^9*M^6 := by
  have hm := a.mid
  obtain ⟨hopen,ha,hb,_⟩ := a.bounded hc hc'
  have hch := (a.rays.bounds hc hc').2.2.1
  have h1 : Z * |balance S x z c| ≤ 10^8*M^5 := by
    rw [balance,abs_mul,←mul_assoc]
    exact (mul_le_mul hn hch (abs_nonneg _) (by positivity)).trans
      (by linarith only [show 0≤ M^5 by positivity])
  refine ⟨h1,?_⟩
  rw [←balance_id hopen,abs_mul,abs_of_nonneg (by linarith only [ha,hm] : 0≤ baseLine c S),
    mul_left_comm]
  exact (mul_le_mul hb h1 (by positivity) (by positivity)).trans
    (by linarith only [show 0≤ M^6 by positivity])

end Box

end Bow
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- AxisTrack2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Bow


structure Track (M Z ω : ℝ) (S x z : Ray) : Prop extends Box M S x z where
  res : 1≤ Z
  pct : 0< ω
  segment : ∃ c d, 0≤ c ∧ d≤ 1 ∧ ω≤ d-c ∧ Near M Z S x z c ∧ Near M Z S x z d

namespace Track
variable {M Z ω : ℝ} {S x z : Ray} (a : Track M Z ω S x z)
include a

theorem unit : ω≤ 1 := by
  obtain ⟨_,_,h1,h2,h3,_⟩ := a.segment
  linarith

theorem compare :
    Z*(det S z)^2 ≤ 256*Z*(det S x)^2 + 10^11*M^4 ∧
    Z*(det S x)^2 ≤ 256*Z*(det S z)^2 + 10^11*M^4 := by
  have hm := a.mid
  have hz := a.res
  obtain ⟨c,d,hc,hd,hcd,hn,_⟩ := a.segment
  have hc' : c≤ 1 := by linarith only [a.pct,hd,hcd]
  obtain ⟨_,_,_,_,_,hp,hp',hq,hq'⟩ := a.bounded hc hc'
  have h := (a.near_bound hz hc hc' hn).2
  have he : |Z*residue S x z c| ≤ 10^9*M^6 := by rwa [abs_mul,abs_of_pos (by positivity)]
  unfold residue at he
  obtain ⟨h1,h2⟩ := abs_le.mp he
  have h3 : 0≤ Z*(det S x)^2 := by positivity
  have h4 : 0≤ Z*(det S z)^2 := by positivity
  constructor
  · apply le_of_mul_le_mul_left _ (show 0< M^2 by positivity)
    linarith only [h1,mul_le_mul_of_nonneg_left hp h4,mul_le_mul_of_nonneg_left hq' h3,
      show 0≤ M^6 by positivity]
  apply le_of_mul_le_mul_left _ (show 0< M^2 by positivity)
  linarith only [h2,mul_le_mul_of_nonneg_left hq h3,mul_le_mul_of_nonneg_left hp' h4,
    show 0≤ M^6 by positivity]

theorem trans :
    ω*Z*det S x*det S z*|axis S x z| ≤ 10^10*M^6 := by
  have hm := a.mid
  have hz := a.res
  have hw := a.pct
  have hp := a.xpos
  have hq := a.zpos
  obtain ⟨c,d,hc,hd,hcd,hn,hnd⟩ := a.segment
  have hc' : c≤ 1 := by linarith
  have hd' : 0≤ d := by linarith
  obtain ⟨hc0,hc1,hc2,_⟩ := a.bounded hc hc'
  obtain ⟨hd0,hd1,hd2,_⟩ := a.bounded hd' hd
  have hh := congrArg (fun y : ℝ => Z*|y|) (balance_move hc0 hd0)
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)< 4),
    abs_of_nonneg hp,abs_of_nonneg hq,abs_of_nonneg (hw.le.trans hcd),
    abs_of_pos (by norm_num : (0:ℝ)< 8)] at hh
  have ht := abs_sub (baseLine c S*balance S x z d) (baseLine d S*balance S x z c)
  rw [abs_mul,abs_mul,abs_of_nonneg (by linarith only [hm,hc1] : 0≤ baseLine c S),
    abs_of_nonneg (by linarith only [hm,hd1] : 0≤ baseLine d S)] at ht
  have h1 := mul_le_mul hc2 (a.near_bound hz hd' hd hnd).1 (by positivity) (by positivity)
  have h2 := mul_le_mul hd2 (a.near_bound hz hc hc' hn).1 (by positivity) (by positivity)
  have h3 := mul_le_mul_of_nonneg_right hcd (show 0≤ Z*det S x*det S z*|axis S x z| by positivity)
  linarith only [hh,mul_le_mul_of_nonneg_left ht (by positivity : 0≤ Z),h1,h2,h3,
    show 0≤ M^6 by positivity]

theorem leftEnd :
    ω*Z*|residue S x z 0| ≤ 10^12*M^6 := by
  have hm := a.mid
  have hz := a.res
  have hw := a.pct
  have hp := a.xpos
  have hq := a.zpos
  obtain ⟨c,d,hc,hd,hcd,hn,_⟩ := a.segment
  have hc' : c≤ 1 := by linarith
  obtain ⟨hc0,hc1,hc2,_⟩ := a.bounded hc hc'
  obtain ⟨h00,h01,h02,_⟩ := a.bounded le_rfl zero_le_one
  have h0 : 0≤ baseLine 0 S := by linarith only [hm,h01]
  have h1 : 0≤ baseLine c S := by linarith only [hm,hc1]
  have he : 8*baseLine c S*balance S x z 0 = 8*baseLine 0 S*balance S x z c -
      4*det S x*det S z*axis S x z*c := by linarith only [balance_move h00 hc0]
  have h2 := le_trans (le_of_eq (congrArg abs he)) (abs_sub _ _)
  simp only [abs_mul,abs_of_nonneg hp,abs_of_nonneg hq,abs_of_nonneg hc,
    abs_of_nonneg h0,abs_of_nonneg h1,abs_of_pos (by norm_num : (0:ℝ)< 8),
    abs_of_pos (by norm_num : (0:ℝ)< 4)] at h2
  have h3 := mul_le_mul h02 (a.near_bound hz hc hc' hn).1 (by positivity) (by positivity)
  have h4 := mul_le_mul a.trans hc' hc (by positivity)
  have h5 := mul_le_mul h3 a.unit hw.le (by positivity)
  have h6 := mul_le_mul_of_nonneg_right hc1 (show 0≤ ω*Z*|balance S x z 0| by positivity)
  have h7 : M*(ω*Z*|balance S x z 0|) ≤ 10^11*M^6 := by
    linarith only [mul_le_mul_of_nonneg_left h2 (show 0≤ ω*Z by positivity),h4,h5,h6,
      show 0≤ M^6 by positivity]
  rw [←balance_id h00,abs_mul,abs_of_nonneg h0]
  linarith only [h7,mul_le_mul_of_nonneg_right h02 (show 0≤ ω*Z*|balance S x z 0| by positivity),
    show 0≤ M^6 by positivity]

theorem small (hs : Z*(det S x)^2 ≤ 10^12*M^4) :
    Z*(det S z)^2 ≤ 10^15*M^4 := by
  linarith only [a.compare.1,hs,show 0≤ M^4 by positivity]

theorem tall (hs : 10^12*M^4 ≤ Z*(det S x)^2) :
    det S x ≤ 32*det S z ∧ det S z ≤ 32*det S x := by
  have hz := a.res
  have hp := a.xpos
  have hq := a.zpos
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
    apply le_of_mul_le_mul_left _ (show 0< Z by positivity)
    linarith only [a.compare.2,hs,show 0≤ Z*(det S z)^2 by positivity]
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
  apply le_of_mul_le_mul_left _ (show 0< Z by positivity)
  linarith only [a.compare.1,hs,show 0≤ Z*(det S x)^2 by positivity]

end Track

end Bow
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- AxisRind2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Bow


theorem Box.det_cap {M : ℝ} {S x z : Ray} (a : Box M S x z) : det S x ≤ M^2 := by
  have hx := a.left
  have hy := a.right
  have hm := a.mid
  have h1 := mul_le_mul hy.hi hx.top hx.bot hm.le
  have h2 := mul_nonneg hy.bot (show (0:ℝ)≤ x.1 by linarith only [hx.lo,hm])
  rw [Prod.fst_sub,Int.cast_sub] at h1
  rw [Prod.snd_sub,Int.cast_sub] at h2
  rw [det_eq];linarith only [h1,h2]

structure Rind (M Z t ω : ℝ) (S x z : Ray) : Prop extends Track M Z ω S x z where
  far : 10^12*M^4 ≤ Z*(det S x)^2
  sep : x≠z
  pos : 0< t
  bot : 100*M^2*t ≤ det S x
  top : det S x ≤ 200*M^2*t

namespace Rind
variable {M Z t ω : ℝ} {S x z : Ray} (a : Rind M Z t ω S x z)
include a

theorem short : t≤ 1 := by
  have hm := a.mid
  apply le_of_mul_le_mul_left _ (show 0< M^2 by positivity)
  linarith only [a.bot,a.det_cap,sq_nonneg M]

theorem lower : M^2*t ≤ det S z :=
  by linarith only [a.bot,(a.tall a.far).1,a.zpos]

theorem upper : det S z ≤ 10^4*M^2*t :=
  by linarith only [a.top,(a.tall a.far).2,show 0≤ M^2*t by have := a.pos;positivity]

theorem axle : ω*Z*t^2*|axis S x z| ≤ 10^10*M^2 := by
  have hm := a.mid
  have hz := a.res
  have hw := a.pct
  have ht := a.pos
  have h1 : M^2*t ≤ det S x := by linarith only [a.bot,a.xpos]
  have h2 := mul_le_mul h1 a.lower (by positivity) a.xpos
  have h3 := mul_le_mul_of_nonneg_right h2 (show 0≤ ω*Z*|axis S x z| by positivity)
  apply le_of_mul_le_mul_left _ (show 0< M^4 by positivity)
  linarith only [a.trans,h3]

theorem arm_bound :
    |det S z*arm S x 0+det S x*arm S z 0| ≤ 10^5*M^3*t := by
  have hm := a.mid
  have ht := a.pos
  obtain ⟨_,_,_,h1,h2,_⟩ := a.bounded le_rfl zero_le_one
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul,abs_mul,abs_of_nonneg a.xpos,abs_of_nonneg a.zpos]
  linarith only [mul_le_mul a.upper h1 (abs_nonneg _) (by positivity),
    mul_le_mul a.top h2 (abs_nonneg _) (by positivity),show 0≤ M^3*t by positivity]

theorem slope_diff :
    ω*Z*t^2*|det S x-det S z| ≤ 10^21*M^2 := by
  have hm := a.mid
  have hz := a.res
  have hw := a.pct
  have ht := a.pos
  obtain ⟨_,ha,hb,_⟩ := a.bounded le_rfl zero_le_one
  have hp := a.xpos
  have hq := a.zpos
  have hA : 0≤ baseLine 0 S := by linarith only [hm,ha]
  have he : 2*(det S x-det S z)*(det S x+det S z)*(baseLine 0 S)^2 =
      8*residue S x z 0 -
      baseLine 0 S*axis S x z*(det S z*arm S x 0+det S x*arm S z 0) :=
    by linarith only [residue_sq S x z 0]
  have hh := le_trans (le_of_eq (congrArg abs he)) (abs_sub _ _)
  simp only [abs_mul,abs_of_nonneg (add_nonneg hp hq),abs_of_nonneg hA,
    abs_of_nonneg (sq_nonneg (baseLine 0 S)),abs_of_pos (by norm_num : (0:ℝ)< 2),
    abs_of_pos (by norm_num : (0:ℝ)< 8)] at hh
  have h1 := mul_le_mul a.leftEnd a.short ht.le (by positivity)
  have h2 := mul_le_mul (mul_le_mul hb a.axle (by positivity) (by positivity))
    a.arm_bound (abs_nonneg _) (by positivity)
  have h3 := mul_le_mul_of_nonneg_left hh (show 0≤ ω*Z*t by positivity)
  have h4 := mul_le_mul (a.lower.trans (le_add_of_nonneg_left hp))
    (pow_le_pow_left₀ (by positivity) ha 2) (sq_nonneg _) (by positivity)
  have h5 := mul_le_mul_of_nonneg_right h4 (show 0≤ ω*Z*t*|det S x-det S z| by positivity)
  have h6 := mul_le_mul_of_nonneg_right h3 ht.le
  have h7 := mul_le_mul_of_nonneg_right h1 ht.le
  have h8 := mul_le_mul_of_nonneg_right h5 ht.le
  apply le_of_mul_le_mul_left _ (show 0< M^4*t by positivity)
  linarith only [h2,h6,h7,h8,show 0≤ M^6*t by positivity]

theorem coord :
    ω*Z*t^3*|(x.1:ℝ)-z.1| ≤ 10^24*M := by
  have hm := a.mid
  have hz := a.res
  have hw := a.pct
  have ht := a.pos
  obtain ⟨_,ha,hb,hx,_⟩ := a.bounded le_rfl zero_le_one
  have hp := a.xpos
  have hA : 0≤ baseLine 0 S := by linarith only [hm,ha]
  have he : 4*det S x*((x.1:ℝ)-z.1) =
      baseLine 0 S*axis S x z+2*(det S x-det S z)*arm S x 0 := by
    have eq : arm S x 0-arm S z 0 = 2*((x.1:ℝ)-z.1) := by
      simp only [arm,baseLine,Prod.fst_sub,Int.cast_sub];ring
    linarith only [axis_arm S x z 0,congrArg (fun b => det S x*b) eq]
  have hh := le_trans (le_of_eq (congrArg abs he)) (abs_add_le _ _)
  simp only [abs_mul,abs_of_nonneg hp,abs_of_nonneg hA,abs_of_pos (by norm_num : (0:ℝ)< 4),
    abs_of_pos (by norm_num : (0:ℝ)< 2)] at hh
  have h1 := mul_le_mul hb a.axle (by positivity) (by positivity)
  have h2 := mul_le_mul a.slope_diff hx (abs_nonneg _) (by positivity)
  have h3 := mul_le_mul_of_nonneg_left hh (show 0≤ ω*Z*t^2 by positivity)
  have h4 := mul_le_mul_of_nonneg_right a.bot (show 0≤ ω*Z*t^2*|(x.1:ℝ)-z.1| by positivity)
  apply le_of_mul_le_mul_left _ (show 0< M^2 by positivity)
  linarith only [h1,h2,h3,h4,show 0≤ M^3 by positivity]

theorem rough : ω*Z*t^3 ≤ 10^28*M := by
  have hm := a.mid
  have hz := a.res
  have hw := a.pct
  have ht := a.pos
  by_cases hh : x.1=z.1
  · have hv : x.2 ≠ z.2 := fun h => a.sep (Prod.ext hh h)
    have hv' : (1:ℝ)≤|(x.2:ℝ)-z.2| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hv)
    have he : det S x-det S z = (S.1:ℝ)*((x.2:ℝ)-z.2) := by rw [det_eq,det_eq,hh];ring
    have ha : M/4≤(S.1:ℝ) := by
      simpa only [baseLine,zero_mul,add_zero] using (a.bounded le_rfl zero_le_one).2.1
    have hb : M/4≤|det S x-det S z| := by
      rw [he,abs_mul,abs_of_nonneg (show 0≤(S.1:ℝ) by linarith)]
      exact ha.trans (le_mul_of_one_le_right (by linarith) hv')
    apply le_of_mul_le_mul_left _ hm
    linarith only [mul_le_mul_of_nonneg_left hb (show 0≤ ω*Z*t^2 by positivity),a.slope_diff,
      mul_le_mul_of_nonneg_left a.short (show 0≤ M*ω*Z*t^2 by positivity),sq_nonneg M]
  have hu : (1:ℝ)≤|(x.1:ℝ)-z.1| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hh)
  linarith only [a.coord,mul_le_mul_of_nonneg_left hu (show 0≤ ω*Z*t^3 by positivity),hm]

end Rind

end Bow
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- AxisBill2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Bow


def ratio (S x : Ray) := (det S x)^2 / pair S x 0

namespace Rind
variable {M Z B t ω : ℝ} {S x z : Ray} (a : Rind M Z t ω S x z)
include a

theorem ready (h : Zoom M Z B) : Span M Z B t ω :=
  ⟨h,a.pos,a.short,a.pct,a.unit,
    by linarith only [a.rough,a.mid]⟩

theorem ratio_bounds : M^2*t^2 ≤ ratio S x ∧ ratio S x ≤ 10^20*M^2*t^2 := by
  have hm := a.mid
  have ht := a.pos
  obtain ⟨_,_,_,_,_,h1,h2,_⟩ := a.bounded le_rfl zero_le_one
  have hp : 0< pair S x 0 := lt_of_lt_of_le (by positivity) h1
  unfold ratio
  constructor
  · apply (le_div_iff₀ hp).mpr
    linarith only [pow_le_pow_left₀ (by positivity) a.bot 2,
      mul_le_mul_of_nonneg_left h2 (show 0≤ M^2*t^2 by positivity),show 0≤ M^4*t^2 by positivity]
  apply (div_le_iff₀ hp).mpr
  linarith only [pow_le_pow_left₀ a.xpos a.top 2,
    mul_le_mul_of_nonneg_left h1 (show 0≤ M^2*t^2 by positivity),show 0≤ M^4*t^2 by positivity]

theorem arc : Arc M S.1 t (thick M Z t ω) (ratio S x) z.1 (det S z) := by
  have hm := a.mid
  have hz := a.res
  have hw := a.pct
  have ht := a.pos
  obtain ⟨_,ha,hb,_,_,h1,_⟩ := a.bounded le_rfl zero_le_one
  have hu : (S.1:ℝ) ≤ 2*M := by
    have he := a.right.hi
    rw [Prod.fst_sub,Int.cast_sub] at he
    linarith only [he,a.left.hi]
  have hp : 0< pair S x 0 := lt_of_lt_of_le (by positivity) h1
  have e : pair S z 0 = (z.1:ℝ)*((S.1:ℝ)-z.1) := by simp [pair,baseLine]
  refine ⟨hm,ht,by unfold thick;positivity,by simpa [baseLine] using ha,hu,
    by linarith only [hm,a.head.lo],a.head.hi,a.lower,?_,a.ratio_bounds.1,a.ratio_bounds.2,?_⟩
  · linarith only [a.upper,show 0≤ M^2*t by positivity]
  have eq : (det S z)^2 - ratio S x*z.1*((S.1:ℝ)-z.1) =
      -(residue S x z 0)/pair S x 0 := by
    rw [residue,ratio,e]
    field_simp;ring
  rw [eq,abs_div,abs_neg,abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  have hk := mul_le_mul_of_nonneg_left h1 (show 0≤ M^4 by positivity)
  unfold thick
  field_simp
  linarith only [a.leftEnd,hk,show 0≤ M^6 by positivity]

theorem span {y : Ray} (b : Rind M Z t ω S x y) :
    (y.1:ℝ)-z.1 ≤ width M Z t ω := by
  have hm := a.mid
  have hz := a.res
  have hw := a.pct
  have ht := a.pos
  refine le_min (by linarith only [b.head.hi,a.head.lo,hm]) ?_
  apply (le_div_iff₀ (by positivity)).mpr
  have h1 : (y.1:ℝ)-z.1 ≤ |(x.1:ℝ)-z.1|+|(x.1:ℝ)-y.1| :=
    by linarith only [le_abs_self ((x.1:ℝ)-z.1),neg_le_abs ((x.1:ℝ)-y.1)]
  linarith only [a.coord,b.coord,hm,
    mul_le_mul_of_nonneg_left h1 (show 0≤ ω*Z*t^3 by positivity)]

end Rind

theorem rind_fiber {M : ℕ} {Z B t ω : ℝ} {S x : Ray} {J : Finset Ray}
    (h : Span M Z B t ω) (hj : ∀ z ∈ J,Rind M Z t ω S x z) :
    (J.card:ℝ) ≤ 36*quoteArc M Z B t ω S := by
  have hz := h.resolution
  have hw := h.pct
  have ht := h.rad
  have hu : Tube M S t (thick M Z t ω) (ratio S x) (width M Z t ω) J := by
    refine ⟨by exact_mod_cast h.base,ht,by unfold thick;positivity,zero_le_one.trans h.width_unit,
      fun z hz => (hj z hz).arc,?_,fun z hz y hy => (hj z hz).span (hj y hy)⟩
    intro z hz
    exact ⟨by exact_mod_cast (hj z hz).head.bot,by exact_mod_cast (hj z hz).head.top⟩
  exact hu.count (selected h).1

theorem in_square {M : ℕ} {x : Ray} (hx : RayBox M M x) :
    x ∈ raySquare (2*M) := by
  obtain ⟨h1,h2,h3,h4⟩ := hx.in_square
  have h5 : x.2 ≤ (M:ℤ) := by exact_mod_cast h4
  rw [raySquare_mem,rayNorm];omega

theorem rind_row {M : ℕ} {Z B t ω : ℝ} {S : Ray} {A : Finset (Ray × Ray)}
    (h : Span M Z B t ω) (hs : S ∈ wall M)
    (ha : ∀ p ∈ A,Rind M Z t ω S p.1 p.2) :
    (A.card:ℝ) ≤ 10^6*(M:ℝ)^2*t*quoteArc M Z B t ω S := by
  have ht := h.rad
  have hz := h.resolution
  have hw := h.pct
  have hq : 0 ≤ quoteArc M Z B t ω S := bill_nn h.rad
    (by unfold thick;positivity) (zero_le_one.trans h.width_unit)
  have h1 : ((A.image Prod.fst).card:ℝ) ≤ 132*(200*M^2*t) := by
    refine stripe_nonzero (by exact_mod_cast h.base) (wall_tip hs).1 (by positivity) ?_ ?_
    · intro x hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      exact in_square (ha _ hp).left
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    have hh := ha _ hp
    have hm := hh.mid
    rw [abs_of_nonneg hh.xpos]
    exact ⟨lt_of_lt_of_le (by positivity) hh.bot,hh.top⟩
  refine le_trans (pack_fibers Prod.fst (B:=36*quoteArc M Z B t ω S)
    (by positivity) h1 ?_) ?_
  · intro V hv x _ hx
    have hi : Set.InjOn (fun y : Ray × Ray => y.2) ↑V := by
      intro p hp q hq h
      exact Prod.ext ((hx p hp).trans (hx q hq).symm) h
    have hj : ∀ y ∈ V.image Prod.snd,Rind M Z t ω S x y := by
      intro y hy
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
      rw [←hx p hp]
      exact ha _ (hv hp)
    have hc := rind_fiber h hj
    rwa [card_image_of_injOn hi] at hc
  linarith only [show 0≤(M:ℝ)^2*t*quoteArc M Z B t ω S by positivity]

theorem rind_bill {M : ℕ} {Z B t ω : ℝ} {A : Finset Ray3}
    (h : Zoom M Z B) (hw : 0< ω)
    (ha : ∀ p ∈ A,Rind M Z t ω p.1 p.2.1 p.2.2) :
    ω*B*A.card ≤ 10^108*(M:ℝ)^4*(1+Real.log M)^2 := by
  rcases A.eq_empty_or_nonempty with h'|⟨p,hp⟩
  · simp only [h',card_empty,Nat.cast_zero,mul_zero];positivity
  have hv := (ha p hp).ready h
  have hb := h.gain
  have hin : ∀ p ∈ A, p.1 ∈ wall M := by
    intro q hq
    have b := ha q hq
    simpa using wall_mem b.left b.right
  have he : (A.card:ℝ) = ∑ S ∈ wall M, ((A.filter (fun p => p.1=S)).card:ℝ) := by
    simpa [nsmul_eq_mul] using
      (sum_fiberwise_of_maps_to hin (fun _ => (1:ℝ))).symm
  have hrow (S) (hs : S ∈ wall M) : ((A.filter (fun p => p.1=S)).card:ℝ) ≤
      10^6*(M:ℝ)^2*t*quoteArc M Z B t ω S := by
    let V := A.filter (fun p => p.1=S)
    have hi : Set.InjOn (fun y : Ray3 => y.2) ↑V := by
      intro p hp q hq h
      exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) h
    have hj : ∀ y ∈ V.image Prod.snd,Rind M Z t ω S y.1 y.2 := by
      intro y hy
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
      rw [←(mem_filter.mp hq).2]
      exact ha _ (mem_filter.mp hq).1
    have hc := rind_row hv hs hj
    rwa [card_image_of_injOn hi] at hc
  rw [he]
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum hrow) (by positivity)) ?_
  rw [←mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (paid_total hv) (sq_nonneg (M:ℝ))]

end Bow
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- AxisTiny -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Bow


structure Tiny (M Z : ℝ) (S x z : Ray) : Prop extends Box M S x z where
  thin : Z*(det S x)^2 ≤ 10^15*M^4
  thin' : Z*(det S z)^2 ≤ 10^15*M^4

def narrow (M : ℕ) (Z : ℝ) := Real.sqrt (10^15*(M:ℝ)^4/Z)

theorem tiny_row {M : ℕ} {Z B : ℝ} {S : Ray} {A : Finset (Ray × Ray)}
    (h : Zoom M Z B) (hs : S ∈ wall M) (ha : ∀ p ∈ A,Tiny M Z S p.1 p.2) :
    (A.card:ℝ) ≤ 10^4*((narrow M Z)^2+(content S:ℝ)^2) := by
  have ht : 0≤ narrow M Z := Real.sqrt_nonneg _
  have hz := h.resolution
  have stripe' {U : Finset Ray} (hu : ∀ x ∈ U,RayBox M M x ∧ Z*(det S x)^2 ≤ 10^15*M^4) :
      (U.card:ℝ) ≤ 66*(narrow M Z+content S) := by
    refine stripe (by exact_mod_cast h.base) (wall_tip hs).1 ht
      (fun _ hx => in_square (hu _ hx).1) ?_
    intro x hx
    unfold narrow
    rw [←Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((le_div_iff₀ (by positivity)).mpr
      (by linarith only [(hu _ hx).2]))
  have hh := stripe' (U:=A.image Prod.fst) (by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact ⟨(ha p hp).left,(ha p hp).thin⟩)
  refine le_trans (pack_fibers Prod.fst (B:=66*(narrow M Z+content S))
    (by positivity) hh ?_) ?_
  · intro V hv x _ hx
    have hi : Set.InjOn (fun y : Ray × Ray => y.2) ↑V := by
      intro p hp q hq h
      exact Prod.ext ((hx p hp).trans (hx q hq).symm) h
    have hc := stripe' (U:=V.image Prod.snd) (by
      intro z hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      exact ⟨(ha p (hv hp)).head,(ha p (hv hp)).thin'⟩)
    rwa [card_image_of_injOn hi] at hc
  linarith only [sq_nonneg (narrow M Z-content S),sq_nonneg (narrow M Z),
    sq_nonneg (content S:ℝ)]

theorem tiny_bill {M : ℕ} {Z B : ℝ} {A : Finset Ray3}
    (h : Zoom M Z B) (ha : ∀ p ∈ A,Tiny M Z p.1 p.2.1 p.2.2) :
    B*A.card ≤ 10^21*(M:ℝ)^4 := by
  have hb := h.gain
  have hz := h.resolution
  have hm : 1≤ M := by exact_mod_cast h.base
  have hin : ∀ p ∈ A, p.1 ∈ wall M := by
    intro q hq
    have b := ha q hq
    simpa using wall_mem b.left b.right
  have he : (A.card:ℝ) = ∑ S ∈ wall M, ((A.filter (fun p => p.1=S)).card:ℝ) := by
    simpa [nsmul_eq_mul] using
      (sum_fiberwise_of_maps_to hin (fun _ => (1:ℝ))).symm
  have hrow (S) (hs : S ∈ wall M) : ((A.filter (fun p => p.1=S)).card:ℝ) ≤
      10^4*((narrow M Z)^2+(content S:ℝ)^2) := by
    let V := A.filter (fun p => p.1=S)
    have hi : Set.InjOn (fun y : Ray3 => y.2) ↑V := by
      intro p hp q hq h
      exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) h
    have hj : ∀ y ∈ V.image Prod.snd,Tiny M Z S y.1 y.2 := by
      intro y hy
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
      rw [←(mem_filter.mp hq).2]
      exact ha _ (mem_filter.mp hq).1
    have hc := tiny_row h hs hj
    rwa [card_image_of_injOn hi] at hc
  rw [he]
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum hrow) hb.le) ?_
  rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
  have h1 : B*(M:ℝ)^2*(narrow M Z)^2 ≤ 10^15*(M:ℝ)^4 := by
    rw [narrow,Real.sq_sqrt (by positivity)]
    exact (mul_le_mul_of_nonneg_right h.flat (by positivity)).trans_eq (by field_simp)
  have h2 := mul_le_mul_of_nonneg_right h.small (show 0≤(M:ℝ)^3 by positivity)
  have h3 := mul_le_mul_of_nonneg_right (wall_card hm) (show 0≤ B*(narrow M Z)^2 by positivity)
  have h4 := mul_le_mul_of_nonneg_left (wall_second M) hb.le
  linarith only [h1,h2,h3,h4,show 0≤(M:ℝ)^4 by positivity]

end Bow
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- AxisShell2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Bow


def rank (p : Ray3) := (wedge p.1 p.2.1).toNat
def shelf (M W : ℕ) :=
  range (Nat.log 2 (M^2)+1) ×ˢ range (Nat.log 2 W+1)
def key (L : Ray3 → ℕ) (p : Ray3) := (Nat.log 2 (rank p), Nat.log 2 (L p))

structure Listed (M W : ℕ) (Z : ℝ) (L : Ray3 → ℕ) (p : Ray3) : Prop where
  count : 0 < L p
  full : L p ≤ W
  track : Track M Z ((L p:ℝ)/W) p.1 p.2.1 p.2.2
  diff : p.2.1 ≠ p.2.2

namespace Listed
variable {M W : ℕ} {Z : ℝ} {L : Ray3 → ℕ} {p : Ray3}
variable (a : Listed M W Z L p)
include a

theorem rank_eq : (rank p:ℝ) = det p.1 p.2.1 := by
  have hp := a.track.xpos
  unfold det at hp ⊢
  unfold rank
  exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast hp : 0≤ wedge p.1 p.2.1)

theorem indexed : key L p ∈ shelf M W := by
  have hh : rank p ≤ M^2 := by
    have hb := a.track.det_cap
    rw [←a.rank_eq] at hb
    exact_mod_cast hb
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b:=2) hh)),
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b:=2) a.full))⟩

theorem selectedKey (hf : 10^12*(M:ℝ)^4 ≤ Z*(det p.1 p.2.1)^2)
    {d : ℕ × ℕ} (hk : key L p=d) :
    Rind M Z (2^d.1/(100*(M:ℝ)^2)) (2^d.2/(W:ℝ)) p.1 p.2.1 p.2.2 ∧
      (L p:ℝ) ≤ 2*(2^d.2/(W:ℝ))*W := by
  have hw := a.count.trans_le a.full
  have hm := a.track.mid
  have hp : rank p ≠ 0 := by
    intro he
    rw [←a.rank_eq,he,Nat.cast_zero] at hf
    linarith only [hf,show (0:ℝ)<(M:ℝ)^4 by positivity]
  subst d
  unfold key
  dsimp only
  have h1 : (2:ℝ)^Nat.log 2 (rank p) ≤ (rank p:ℝ) :=
    by exact_mod_cast Nat.pow_log_le_self 2 hp
  have h2 : (rank p:ℝ)<(2:ℝ)^(Nat.log 2 (rank p)+1) :=
    by exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1< 2) (rank p)
  have h3 : (2:ℝ)^Nat.log 2 (L p) ≤ (L p:ℝ) :=
    by exact_mod_cast Nat.pow_log_le_self 2 a.count.ne'
  have h4 : (L p:ℝ)<(2:ℝ)^(Nat.log 2 (L p)+1) :=
    by exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1< 2) (L p)
  rw [a.rank_eq] at h1 h2
  rw [pow_succ] at h2 h4
  have hh : Track M Z (2^Nat.log 2 (L p)/(W:ℝ)) p.1 p.2.1 p.2.2 := by
    refine ⟨a.track.toBox,a.track.res,by positivity,?_⟩
    obtain ⟨c,d,hc,hd,he,hq⟩ := a.track.segment
    exact ⟨c,d,hc,hd,(div_le_div_of_nonneg_right h3 (by positivity)).trans he,hq⟩
  refine ⟨⟨hh,hf,a.diff,by positivity,?_,?_⟩,?_⟩
  · rw [mul_div_cancel₀ _ (by positivity)];exact h1
  · field_simp;linarith only [h2]
  · field_simp;linarith only [h4]

end Listed

theorem tall_sum {M W : ℕ} {Z B : ℝ} {L : Ray3 → ℕ} {A : Finset Ray3}
    (h : Zoom M Z B) (hw : 1≤ W) (a : ∀ p ∈ A, Listed M W Z L p)
    (hf : ∀ p ∈ A,10^12*(M:ℝ)^4 ≤ Z*(det p.1 p.2.1)^2) :
    B*(∑ p ∈ A,(L p:ℝ)) ≤
      10^109*(M:ℝ)^4*(1+Real.log M)^2*W*(shelf M W).card := by
  have hb := h.gain
  have hm := h.base
  have hi : ∀ p ∈ A,key L p ∈ shelf M W := fun p hp => (a p hp).indexed
  rw [←sum_fiberwise_of_maps_to hi (fun p => (L p:ℝ)),mul_sum,
    mul_comm _ ((shelf M W).card:ℝ),←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun d hd => ?_
  let V := A.filter (fun p => key L p=d)
  let t := (2:ℝ)^d.1/(100*(M:ℝ)^2)
  let ω := (2:ℝ)^d.2/(W:ℝ)
  have hx (p) (hp : p ∈ V) :
      Rind M Z t ω p.1 p.2.1 p.2.2 ∧ (L p:ℝ) ≤ 2*ω*W := by
    obtain ⟨hp,hk⟩ := mem_filter.mp hp
    exact (a _ hp).selectedKey (hf _ hp) hk
  have ho : 0< ω := by unfold ω;positivity
  have h1 := rind_bill h ho (A:=V) (fun p hp => (hx p hp).1)
  have h2 := sum_le_sum (s:=V) (fun p hp => (hx p hp).2)
  rw [sum_const,nsmul_eq_mul] at h2
  refine le_trans (mul_le_mul_of_nonneg_left h2 hb.le) ?_
  linarith only [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg W),
    show 0≤(M:ℝ)^4*(1+Real.log M)^2*W by positivity]

def expense (M W : ℕ) := 10^110*(M:ℝ)^4*(1+Real.log M)^2*((shelf M W).card+1:ℝ)

theorem oriented_sum {M W : ℕ} {Z B : ℝ} {L : Ray3 → ℕ} {A : Finset Ray3}
    (h : Zoom M Z B) (hw : 1≤ W) (a : ∀ p ∈ A, Listed M W Z L p) :
    B*(∑ p ∈ A,(L p:ℝ)) ≤ expense M W * W := by
  let f := fun p : Ray3 => 10^12*(M:ℝ)^4 ≤ Z*(det p.1 p.2.1)^2
  let V := A.filter (fun p => ¬ f p)
  have h1 := tall_sum (A:=A.filter f) h hw (L:=L)
    (fun p hp => a _ (mem_filter.mp hp).1) (fun _ hp => (mem_filter.mp hp).2)
  have h2 := tiny_bill (A:=V) h (by
    intro p hp
    obtain ⟨hp,hf⟩ := mem_filter.mp hp
    have hn := le_of_not_ge hf
    have hh := (a _ hp).track
    exact ⟨hh.toBox,by linarith only [hn,show 0≤(M:ℝ)^4 by positivity],hh.small hn⟩)
  have h3 : (∑ p ∈ V,(L p:ℝ)) ≤ V.card*(W:ℝ) := by
    simpa [nsmul_eq_mul] using sum_le_card_nsmul V (fun p => (L p:ℝ)) (W:ℝ)
      (fun _ hp => by exact_mod_cast (a _ (mem_filter.mp hp).1).full)
  have h4 : (1:ℝ) ≤ (1+Real.log M)^2 := one_le_pow₀
    (le_add_of_nonneg_right (Real.log_nonneg h.base))
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0≤(M:ℝ)^4*W by positivity)
  rw [← sum_filter_add_sum_filter_not A f]
  unfold expense
  unfold V at h2 h3
  linarith only [h1,mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg W),
    mul_le_mul_of_nonneg_left h3 h.gain.le,h5,show 0≤(M:ℝ)^4*W by positivity,
    show 0≤(M:ℝ)^4*(1+Real.log M)^2*W*(shelf M W).card by positivity]

end Bow
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- AxisVisitors -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Bow


def face (p : Ray × Ray) :=
  if 0 ≤ det (p.1+p.2) p.1 then p.1 else p.2
def flip (S x : Ray) : Ray × Ray := (x,S-x)
def twins (S x : Ray) : Finset (Ray × Ray) := {flip S x,flip S (S-x)}
def label (p : ℕ × Ray4) : Ray3 :=
  (p.2.1.1+p.2.1.2,face p.2.1,face p.2.2)
def visitors (A : Finset (ℕ × Ray4)) (r : Ray3) :=
  (A.filter (fun p => label p=r)).image Prod.fst

theorem face_pair (p : Ray × Ray) :
    (face p = p.1 ∧ p.1+p.2-face p=p.2) ∨
    (face p = p.2 ∧ p.1+p.2-face p=p.1) := by
  unfold face;split
  · exact Or.inl ⟨rfl,by abel⟩
  exact Or.inr ⟨rfl,by abel⟩

theorem face_pos (p : Ray × Ray) : 0 ≤ det (p.1+p.2) (face p) := by
  unfold face;split
  · assumption
  have h : det (p.1+p.2) p.1 + det (p.1+p.2) p.2 = 0 := by
    simp only [det_eq,Prod.fst_add,Prod.snd_add,Int.cast_add];ring
  linarith

theorem face_mem (p : Ray × Ray) : p ∈ twins (p.1+p.2) (face p) := by
  rw [twins,mem_insert,mem_singleton]
  rcases face_pair p with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact Or.inl (Prod.ext h1.symm h2.symm)
  exact Or.inr (Prod.ext h2.symm (by simp [flip,h1]))

theorem face_box {M : ℝ} (p : Ray × Ray) (hx : RayBox M M p.1) (hy : RayBox M M p.2) :
    RayBox M M (face p) ∧ RayBox M M (p.1+p.2-face p) := by
  rcases face_pair p with ⟨h1,h2⟩|⟨h1,h2⟩
  · rw [h2,h1];exact ⟨hx,hy⟩
  rw [h2,h1];exact ⟨hy,hx⟩

theorem face_bend (p : Ray × Ray) (c : ℝ) :
    bend c (face p) + bend c (p.1+p.2-face p) = bend c p.1 + bend c p.2 := by
  rcases face_pair p with ⟨h1,h2⟩|⟨h1,h2⟩
  · rw [h2,h1]
  rw [h2,h1,add_comm]

def gap (p : Ray4) (c : ℝ) := bendDelta p.1.1 p.1.2 p.2.1 p.2.2 c

structure Hit (M W : ℕ) (Z : ℝ) (p : ℕ × Ray4) : Prop where
  card : p.1 < W
  four : FourRays M M p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2
  diff : p.2.1.1≠p.2.2.1
  diff' : p.2.1.1≠p.2.2.2
  lo : Z*|gap p.2 ((p.1:ℝ)/W)| ≤ 10^6*M
  hi : Z*|gap p.2 (((p.1:ℝ)+1)/W)| ≤ 10^6*M

namespace Hit
variable {M W : ℕ} {Z : ℝ} {p : ℕ × Ray4}
variable (b : Hit M W Z p)
include b

theorem box : Box M (label p).1 (label p).2.1 (label p).2.2 := by
  have h1 := face_box p.2.1 b.four.xmem b.four.ymem
  have h2 := face_box p.2.2 b.four.zmem b.four.wmem
  rw [←b.four.balanced] at h2
  refine ⟨h1.1,h1.2,h2.1,h2.2,face_pos _,?_⟩
  simpa only [label,←b.four.balanced] using face_pos p.2.2

theorem distinct : (label p).2.1 ≠ (label p).2.2 := by
  change face p.2.1 ≠ face p.2.2
  intro he
  have ha := b.four.balanced
  rcases face_pair p.2.1 with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
    rcases face_pair p.2.2 with ⟨h3,h4⟩|⟨h3,h4⟩
  · exact b.diff (h1.symm.trans (he.trans h3))
  · exact b.diff' (h1.symm.trans (he.trans h3))
  · rw [ha,he] at h2
    exact b.diff' (h2.symm.trans h4)
  rw [ha,he] at h2
  exact b.diff (h2.symm.trans h4)

theorem near {c : ℝ} (hc : Z*|gap p.2 c| ≤ 10^6*M) :
    Near M Z (label p).1 (label p).2.1 (label p).2.2 c := by
  have h2 := face_bend p.2.2 c
  rw [←b.four.balanced] at h2
  unfold Near label bendDelta
  unfold gap bendDelta at hc
  dsimp only
  have he : bend c (face p.2.1) + bend c (p.2.1.1+p.2.1.2-face p.2.1)
      - bend c (face p.2.2) - bend c (p.2.1.1+p.2.1.2-face p.2.2) =
      bend c p.2.1.1+bend c p.2.1.2-bend c p.2.2.1-bend c p.2.2.2 :=
      by linarith only [face_bend p.2.1 c,h2]
  rwa [he]

end Hit

theorem listed_family {M W : ℕ} {Z : ℝ} {A : Finset (ℕ × Ray4)}
    (hz : 1≤ Z) (ha : ∀ p ∈ A,Hit M W Z p) {r : Ray3} (hr : r ∈ A.image label) :
    Listed M W Z (fun q => (visitors A q).card) r := by
  have ht (i) (hi : i ∈ visitors A r) :
      i< W ∧ Box M r.1 r.2.1 r.2.2 ∧ r.2.1 ≠ r.2.2 ∧
      Near M Z r.1 r.2.1 r.2.2 ((i:ℝ)/W) ∧
      Near M Z r.1 r.2.1 r.2.2 (((i:ℝ)+1)/W) := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    rw [←he]
    have b := ha p hp
    exact ⟨b.card,b.box,b.distinct,b.near b.lo,b.near b.hi⟩
  have hv : (visitors A r).Nonempty := by
    obtain ⟨p,hp,he⟩ := mem_image.mp hr
    exact ⟨p.1,mem_image_of_mem Prod.fst (mem_filter.mpr ⟨hp,he⟩)⟩
  let V := visitors A r
  let i := V.min' hv
  let j := V.max' hv
  have hi := ht i (V.min'_mem hv)
  have hj := ht j (V.max'_mem hv)
  have hw : 0< W := Nat.zero_lt_of_lt hi.1
  have hp : 0< V.card := card_pos.mpr hv
  have hu : V ⊆ range W := fun n hn => mem_range.mpr (ht n hn).1
  have hc : V.card ≤ W := by simpa using card_le_card hu
  refine ⟨hp,hc,⟨hi.2.1,hz,by change 0<(V.card:ℝ)/W;positivity,?_⟩,hi.2.2.1⟩
  refine ⟨(i:ℝ)/W,((j:ℝ)+1)/W,by positivity,?_,?_,hi.2.2.2.1,hj.2.2.2.2⟩
  · apply (div_le_iff₀ (by positivity : (0:ℝ)< W)).mpr
    rw [one_mul]
    exact_mod_cast hj.1
  have hb : V ⊆ Icc i j := fun n hn => mem_Icc.mpr ⟨V.min'_le n hn,V.le_max' n hn⟩
  have hc' := card_le_card hb
  rw [Nat.card_Icc] at hc'
  rw [←sub_div]
  exact div_le_div_of_nonneg_right (le_sub_iff_add_le.mpr
    (by exact_mod_cast (show V.card+i≤ j+1 by omega))) (by positivity)


end Bow
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- AxisOff -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Bow


theorem offdiag {M W : ℕ} {Z B : ℝ} {A : Finset (ℕ × Ray4)}
    (h : Zoom M Z B) (hw : 1≤ W) (ha : ∀ p ∈ A,Hit M W Z p) :
    B*A.card ≤ 4*expense M W*W := by
  have hx := oriented_sum h hw (L:=fun r => (visitors A r).card)
    (A:=A.image label) (fun _ hr => listed_family h.resolution ha hr)
  have he : (A.card:ℝ) = ∑ r ∈ A.image label, ((A.filter (fun p => label p=r)).card:ℝ) := by
    simpa [nsmul_eq_mul] using (sum_fiberwise_of_maps_to (g:=label) (s:=A) (t:=A.image label)
      (fun _ hp => mem_image_of_mem label hp) (fun _ => (1:ℝ))).symm
  have hc (r) (_ : r ∈ A.image label) :
      ((A.filter (fun p => label p=r)).card:ℝ) ≤ 4*((visitors A r).card:ℝ) := by
    have hs : A.filter (fun p => label p=r) ⊆
        (visitors A r) ×ˢ twins r.1 r.2.1 ×ˢ twins r.1 r.2.2 := by
      intro p hp
      refine mem_product.mpr ⟨mem_image_of_mem Prod.fst hp,?_⟩
      obtain ⟨hp,hr⟩ := mem_filter.mp hp
      rw [←hr]
      refine mem_product.mpr ⟨face_mem p.2.1,?_⟩
      simpa only [label,←(ha _ hp).four.balanced] using face_mem p.2.2
    have h0 (S x : Ray) : (twins S x).card ≤ 2 :=
      (card_insert_le ..).trans (by simp)
    have h1 := card_le_card hs
    rw [card_product,card_product] at h1
    rw [mul_comm]
    exact_mod_cast h1.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (h0 _ _) (h0 _ _)))
  rw [he]
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum hc) h.gain.le) ?_
  rw [←mul_sum]
  linarith only [hx]

theorem offdiag_sum {M W : ℕ} {Z B : ℝ} {J : ℕ → Finset Ray4}
    (h : Zoom M Z B) (hw : 1≤ W)
    (ha : ∀ i ∈ range W,∀ p ∈ J i,Hit M W Z (i,p)) :
    B*(∑ i ∈ range W, ((J i).card:ℝ)) ≤ 4*expense M W*W := by
  let A := (range W).biUnion (fun i => (J i).image (Prod.mk i))
  have hs (p) (hp : p ∈ A) : Hit M W Z p := by
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact ha _ hi _ hq
  have ht := offdiag h hw hs
  have hd : Set.PairwiseDisjoint (↑(range W) : Set ℕ) (fun i => (J i).image (Prod.mk i)) := by
    intro i _ j _ hn
    apply disjoint_left.mpr
    intro p hp hp'
    obtain ⟨_,_,rfl⟩ := mem_image.mp hp
    obtain ⟨_,_,h⟩ := mem_image.mp hp'
    exact hn (congrArg Prod.fst h).symm
  have hc : A.card = ∑ i ∈ range W,(J i).card := by
    unfold A
    rw [card_biUnion hd]
    exact sum_congr rfl fun _ _ => card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
  rwa [hc,Nat.cast_sum] at ht


end Bow
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Bow


theorem balanced_offdiag {M W : ℕ} {T : ℝ} {J : ℕ → Finset Ray4}
    (ht : 1≤ T) (hm : (M:ℝ)=T^20) (hw : 1≤ W)
    (ha : ∀ i ∈ range W,∀ p ∈ J i, Hit M W (T^57) (i,p)) :
    T^12*(∑ i ∈ range W, ((J i).card:ℝ)) ≤ 4*expense M W*W := by
  apply offdiag_sum _ hw ha
  rw [hm]
  refine ⟨one_le_pow₀ ht,one_le_pow₀ ht,by positivity,?_,?_,?_,?_⟩
  · ring_nf; exact le_rfl
  · rw [←pow_mul,←pow_add]
    exact pow_le_pow_right₀ ht (by norm_num)
  · rw [←pow_mul,←pow_add]
    exact pow_le_pow_right₀ ht (by norm_num)
  exact pow_le_pow_right₀ ht (by norm_num)


end Bow
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
