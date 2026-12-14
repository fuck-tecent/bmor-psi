import Conjectures.TwinPrimes.JointQuadraticPriceForTwoPairsWithLiveColumnWeights.Basics

namespace Joint
open Finset
noncomputable section
open scoped Classical

def inc (a a' b b' c c' : ℝ) :=
  a'*(b+b')*(c+c')+a*b'*(c+c')+a*b*c'

def incNet (a a' d d' f f' e e' p p' l l' : ℝ) :=
  4 * inc a a' d d' f f' + 2 * inc d d' p p' l l' -
    inc d d' p p' p p' - inc d d' l l' l l' - inc a a' e e' e e'

theorem net_eq (a a' d d' f f' e e' p p' l l' : ℝ) :
    incNet a a' d d' f f' e e' p p' l l' =
    (4*(a+a')*(d+d')*(f+f') - (d+d')*((p+p')-(l+l'))^2 - (a+a')*(e+e')^2) -
    (4*a*d*f-d*(p-l)^2-a*e^2) := by
  unfold incNet inc
  ring

structure RangeB (v lo hi : ℝ) : Prop where
  zero : 0 ≤ lo
  left : lo ≤ v
  right : v ≤ hi

theorem mul_inc {a b c d e f al bl cl dl el fl ah bh ch dh eh fh : ℝ}
    (a0 : RangeB a al ah) (b0 : RangeB b bl bh)
    (c0 : RangeB c cl ch) (d0 : RangeB d dl dh)
    (e0 : RangeB e el eh) (f0 : RangeB f fl fh) :
    RangeB (inc a b c d e f) (inc al bl cl dl el fl) (inc ah bh ch dh eh fh) := by
  obtain ⟨a1,a2,a3⟩ := a0
  obtain ⟨b1,b2,b3⟩ := b0
  obtain ⟨c1,c2,c3⟩ := c0
  obtain ⟨d1,d2,d3⟩ := d0
  obtain ⟨e1,e2,e3⟩ := e0
  obtain ⟨f1,f2,f3⟩ := f0
  have ca := a1.trans a2
  have cb := b1.trans b2
  have cc := c1.trans c2
  have cd := d1.trans d2
  have ce := e1.trans e2
  have cf := f1.trans f2
  have da := ca.trans a3
  have db := cb.trans b3
  have dc := cc.trans c3
  have dd := cd.trans d3
  have de := ce.trans e3
  have df := cf.trans f3
  unfold inc
  exact ⟨by positivity,by gcongr,by gcongr⟩

def floorNet (X Y Z : ℝ) :=
  4 * inc (Y^2) (1.727*(Y*Z+Z^2)) (1.727*(X^2+X*Y)+Y^2) (1.727*(2*X*Z+Y*Z+Z^2)) (0.607*X^2+0.221*X*Y+0.260*Y^2) (1.137*(X*Z+Z^2)+0.443*Y*Z) +
  2 * inc (1.727*(X^2+X*Y)+Y^2) (1.727*(2*X*Z+Y*Z+Z^2)) (0.652*Y^2) (0.352*X*Z+1.385*Y*Z+2.079*Z^2) (0.640*X*Y) (0) -
  inc (1.728*(X^2+X*Y)+Y^2) (1.728*(2*X*Z+Y*Z+Z^2)) (0.653*Y^2) (0.353*X*Z+1.387*Y*Z+2.081*Z^2) (0.653*Y^2) (0.353*X*Z+1.387*Y*Z+2.081*Z^2) -
  inc (1.728*(X^2+X*Y)+Y^2) (1.728*(2*X*Z+Y*Z+Z^2)) (0.641*X*Y) (0) (0.641*X*Y) (0) -
  inc (Y^2) (1.728*(Y*Z+Z^2)) (1.728*X^2+2.027*X*Y+0.653*Y^2) (1.728*(2*X*Z+Z^2)+1.034*Y*Z) (1.728*X^2+2.027*X*Y+0.653*Y^2) (1.728*(2*X*Z+Z^2)+1.034*Y*Z)

set_option maxHeartbeats 1500000 in
theorem numeric {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
    Z^6/2 ≤ floorNet X Y Z := by
  apply sub_nonneg.mp
  unfold floorNet inc
  ring_nf
  positivity

def posed (s R h C X Y Z : ℝ) :=
  incNet (Y^2) ((2-2*h)*(Y*Z+Z^2)) ((2-2*h)*(X^2+X*Y)+Y^2) ((2-2*h)*(2*X*Z+Y*Z+Z^2)) (F0 R h C X Y) ((2-2*R-4*C+4*con R h C)*(X*Z+Z^2)+(4-4*R-6*C+4*con R h C)*Y*Z) (E0 R h C X Y) ((2-2*h)*(2*X*Z+Z^2)+(4-2*R-2*h-2*C)*Y*Z) ((2-R-C)*Y^2) ((C-tilt s R C)*X*Z+(4-2*R-C-tilt s R C-2*h)*Y*Z+(2+C-tilt s R C-2*h)*Z^2) (tilt s R C*X*Y) ((0:ℝ))

theorem tj_bounds {s b R h C : ℝ} (P : Params s b R h C) :
    0.64072 ≤ tilt s R C ∧ tilt s R C ≤ 0.64078 ∧
    0.95468 ≤ con R h C ∧ con R h C ≤ 0.95474 := by
  obtain ⟨r1,r2⟩ := P.rb
  obtain ⟨c1,c2⟩ := P.cb
  obtain ⟨h1,h2⟩ := P.hb
  obtain ⟨s1,s2⟩ := P.sb
  have pos : 0 < 1-s := by linarith
  unfold con tilt m
  refine ⟨(le_div_iff₀ pos).2 ?_, (div_le_iff₀ pos).2 ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg (show 0 ≤ 2-R-C-0.65280 by linarith) (show 0 ≤ s by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ 0.65282-(2-R-C) by linarith) (show 0 ≤ s by linarith)]
  · nlinarith [mul_le_mul (show 1-R ≤ 0.64591 by linarith) (show 1+h ≤ 1.13617 by linarith)
      (show 0 ≤ 1+h by linarith) (by norm_num)]
  · nlinarith [mul_le_mul (show 0.64590 ≤ 1-R by linarith) (show 1.13616 ≤ 1+h by linarith)
      (by norm_num) (by linarith)]

set_option maxHeartbeats 2500000 in
theorem tj_incr {s b R h C X Y Z : ℝ} (P : Params s b R h C)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
    Z^6/2 ≤ posed s R h C X Y Z := by
  obtain ⟨r1,r2⟩ := P.rb
  obtain ⟨c1,c2⟩ := P.cb
  obtain ⟨h1,h2⟩ := P.hb
  obtain ⟨l1,l2,t1,t2⟩ := tj_bounds P
  have ia : RangeB (Y^2) (Y^2) (Y^2) := by
    exact ⟨sq_nonneg _,le_rfl,le_rfl⟩
  have ia1 : RangeB ((2-2*h)*(Y*Z+Z^2)) (1.727*(Y*Z+Z^2)) (1.728*(Y*Z+Z^2)) := by
    refine ⟨by positivity,?_,?_⟩ <;> gcongr <;> linarith only [r1,r2,c1,c2,h1,h2,l1,l2,t1,t2]
  have idrow : RangeB ((2-2*h)*(X^2+X*Y)+Y^2) (1.727*(X^2+X*Y)+Y^2) (1.728*(X^2+X*Y)+Y^2) := by
    refine ⟨by positivity,?_,?_⟩ <;> gcongr <;> linarith only [r1,r2,c1,c2,h1,h2,l1,l2,t1,t2]
  have idrow1 : RangeB ((2-2*h)*(2*X*Z+Y*Z+Z^2)) (1.727*(2*X*Z+Y*Z+Z^2)) (1.728*(2*X*Z+Y*Z+Z^2)) := by
    refine ⟨by positivity,?_,?_⟩ <;> gcongr <;> linarith only [r1,r2,c1,c2,h1,h2,l1,l2,t1,t2]
  have iffloor : RangeB (F0 R h C X Y) (0.607*X^2+0.221*X*Y+0.260*Y^2) (0.609*X^2+0.223*X*Y+0.261*Y^2) := by
    unfold F0
    refine ⟨by positivity,?_,?_⟩ <;> gcongr <;> linarith only [r1,r2,c1,c2,h1,h2,l1,l2,t1,t2]
  have iffloor1 : RangeB ((2-2*R-4*C+4*con R h C)*(X*Z+Z^2)+(4-4*R-6*C+4*con R h C)*Y*Z) (1.137*(X*Z+Z^2)+0.443*Y*Z) (1.140*(X*Z+Z^2)+0.445*Y*Z) := by
    refine ⟨by positivity,?_,?_⟩ <;> gcongr <;> linarith only [r1,r2,c1,c2,h1,h2,l1,l2,t1,t2]
  have ie : RangeB (E0 R h C X Y) (1.727*X^2+2.026*X*Y+0.652*Y^2) (1.728*X^2+2.027*X*Y+0.653*Y^2) := by
    unfold E0
    refine ⟨by positivity,?_,?_⟩ <;> gcongr <;> linarith only [r1,r2,c1,c2,h1,h2,l1,l2,t1,t2]
  have ie1 : RangeB ((2-2*h)*(2*X*Z+Z^2)+(4-2*R-2*h-2*C)*Y*Z) (1.727*(2*X*Z+Z^2)+1.033*Y*Z) (1.728*(2*X*Z+Z^2)+1.034*Y*Z) := by
    refine ⟨by positivity,?_,?_⟩ <;> gcongr <;> linarith only [r1,r2,c1,c2,h1,h2,l1,l2,t1,t2]
  have ip : RangeB ((2-R-C)*Y^2) (0.652*Y^2) (0.653*Y^2) := by
    refine ⟨by positivity,?_,?_⟩ <;> gcongr <;> linarith only [r1,r2,c1,c2,h1,h2,l1,l2,t1,t2]
  have ip1 : RangeB ((C-tilt s R C)*X*Z+(4-2*R-C-tilt s R C-2*h)*Y*Z+(2+C-tilt s R C-2*h)*Z^2) (0.352*X*Z+1.385*Y*Z+2.079*Z^2) (0.353*X*Z+1.387*Y*Z+2.081*Z^2) := by
    refine ⟨by positivity,?_,?_⟩ <;> gcongr <;> linarith only [r1,r2,c1,c2,h1,h2,l1,l2,t1,t2]
  have il : RangeB (tilt s R C*X*Y) (0.640*X*Y) (0.641*X*Y) := by
    refine ⟨by positivity,?_,?_⟩ <;> gcongr <;> linarith only [r1,r2,c1,c2,h1,h2,l1,l2,t1,t2]
  have il1 : RangeB ((0:ℝ)) (0) (0) := by
    exact ⟨le_rfl,le_rfl,le_rfl⟩
  have pp := (mul_inc ia ia1 idrow idrow1 iffloor iffloor1).left
  have qq := (mul_inc idrow idrow1 ip ip1 il il1).left
  have rr := (mul_inc idrow idrow1 ip ip1 ip ip1).right
  have ss := (mul_inc idrow idrow1 il il1 il il1).right
  have tt := (mul_inc ia ia1 ie ie1 ie ie1).right
  apply (numeric hx hy hz).trans
  unfold floorNet posed incNet
  exact sub_le_sub (sub_le_sub (sub_le_sub
    (add_le_add (mul_le_mul_of_nonneg_left pp (by norm_num))
      (mul_le_mul_of_nonneg_left qq (by norm_num))) rr) ss) tt

set_option maxHeartbeats 700000 in
theorem expand_det (s R h C u v : ℝ) :
    det s R h C u v = (u-v)^2 * core s R h C (1-u-v) (u-v) +
      posed s R h C (1-u-v) (u-v) v := by
  let X := 1-u-v
  let Y := u-v
  let Z := v
  have a0 : (Y^2)+((2-2*h)*(Y*Z+Z^2)) = lhs h u v := by unfold lhs Y Z; ring
  have d0 : ((2-2*h)*(X^2+X*Y)+Y^2) = D0 h X Y := by unfold D0; ring
  have d1 : D0 h X Y + ((2-2*h)*(2*X*Z+Y*Z+Z^2)) = lhs h (1-v) (1-u) := by unfold D0 lhs X Y Z; ring
  have f1 : (F0 R h C X Y)+((2-2*R-4*C+4*con R h C)*(X*Z+Z^2)+(4-4*R-6*C+4*con R h C)*Y*Z) = base R h C u v := by unfold base F0 X Y Z; ring
  have e1 : (E0 R h C X Y)+((2-2*h)*(2*X*Z+Z^2)+(4-2*R-2*h-2*C)*Y*Z) = lin R h C (1-v) (1-u) := by unfold lin E0 X Y Z; ring
  have p1 : (((2-R-C)*Y^2)+((C-tilt s R C)*X*Z+(4-2*R-C-tilt s R C-2*h)*Y*Z+(2+C-tilt s R C-2*h)*Z^2)) - ((tilt s R C*X*Y)+(0:ℝ)) = adj s R h C u v := by unfold adj X Y Z; ring
  change _ = Y^2 * core s R h C X Y + posed s R h C X Y Z
  unfold posed
  rw [net_eq,d0,a0,d1,f1,p1,e1]
  unfold det core
  ring

end
end Joint
