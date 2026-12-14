import Mathlib

noncomputable section


namespace VizFour

def d : ℝ := 1401/2000
def t : ℝ := 3*d-2

structure S where
  e : ℝ
  j : ℝ
  z : ℝ
  n : ℝ
  k : ℝ
  L : ℝ
  P : ℝ
  V : ℝ

def Y (x y : ℝ) := y*(t+y-x)
def H (x y : ℝ) := d+t+y-x*(2-y)
def R (o g : ℝ) (A B : S) := g+o-A.j-B.j
def D (x y : ℝ) := 1-2*d+x+y-2*x*y
def r₂ (y l : ℝ) := 3-2*y-l
def r₃ (x y l : ℝ) := 5-3*y-4*l/3-2*((d-x)/(1-x))

structure Side (x y o g : ℝ) (A B : S) : Prop where
  hx : 0 ≤ x
  hy : 0 ≤ y
  ux : x ≤ 251/500
  uy : y ≤ 251/500
  hz : 0 ≤ A.z
  hn : 0 ≤ A.n
  hk : 0 ≤ A.k
  hl : 0 ≤ A.L
  hv : 0 ≤ A.V
  vo : o ≤ A.z+A.k+A.V
  cap : A.L*(2-y) ≤ 4*(t+y)
  cap' : A.L*(1-y) ≤ 2*(d-y)
  upd : 7*(12-6*y-B.L)*A.L ≤ 144*(t+y)
  c2 : r₂ y B.L*A.V ≤ A.z+Y x y+3*H x y*A.n
  c3 : r₃ x y B.L*A.V ≤ A.z+Y x y+5*H x y*A.n
  gz : R o g A B ≤ o-B.z
  pz : o+A.P ≤ x*y+A.j-A.z
  low : d-3*t+2*y-x-3*x*y+4*A.e-4*B.e-2*A.j+2*B.j+2*A.k+4*A.z+(6-5*x-A.L)*A.n ≤
    (1-y)*A.L+2*o
  one : D x y+(1-x)*A.n+(1-y)*B.n+A.k ≤ R o g A B
  two : D x y+1-d-x+(2-3*x)*A.n+2*(1-y)*B.n+A.k ≤
    R o g A B+g+B.e-A.e-B.j-B.P

def U (i : Bool) (x y : ℝ) :=
  if i then 144*(t+x)*(2-y) else 2*(d-x)
def W (i : Bool) (x y : ℝ) :=
  if i then 7*((12-6*x)*(2-y)-4*(t+y)) else 1-x

structure Rate (i : Bool) (x y l a b c : ℝ) : Prop where
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  ka : a ≤ 1-l/2
  za : a+b+c ≤ 1+l/2
  hw : 0 < W i x y
  cost : 0 ≤ (1-x)*b*((3-2*y)*W i x y-U i x y) +
    c*(((5-3*y)*(1-x)-2*(d-x))*W i x y-4*U i x y*(1-x)/3) -
    (1-x)*W i x y*a
  eta : (3*b+5*c)*H x y ≤ 1-x+l*(1-3*x/2)

def Cert (p q : ℝ) : Prop :=
  ∃ (i : Bool) (l a b c f h j : ℝ),
    0 ≤ l ∧ l ≤ 1 ∧ a+f ≤ 1 ∧ b+c+h+j ≤ 2+l-2*(a+f) ∧
    Rate i p q l a b c ∧ Rate i q p l f h j ∧
    0 < 1-2*d+p+q-3*p*q+l*(1-d-(p+q)/2)+(a+f)*p*q-
      (b+c)*Y p q-(h+j)*Y q p

variable {x y o g : ℝ} {A B : S}

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
theorem bound (s : Side x y o g A B) (r : Side y x o g B A)
    (i : Bool) : B.L*W i x y ≤ U i x y := by
  cases i with
  | false => exact r.cap'
  | true =>
    have hp : 0 ≤ 2-y := by linarith only [s.uy]
    change B.L*(7*((12-6*x)*(2-y)-4*(t+y))) ≤ 144*(t+x)*(2-y)
    linarith only [mul_le_mul_of_nonneg_right r.upd hp,
      mul_le_mul_of_nonneg_right s.cap r.hl]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
theorem charge (s : Side x y o g A B) (r : Side y x o g B A)
    {i : Bool} {l a b c : ℝ} (v : Rate i x y l a b c) :
    a*o ≤ a*A.k+(a+b+c)*A.z+(b+c)*Y x y+
      (1-x+l*(1-3*x/2))*A.n := by
  have px : 0 < 1-x := by linarith only [s.ux]
  have p := bound s r i
  have eq : r₃ x y B.L*(1-x) = (5-3*y-4*B.L/3)*(1-x)-2*(d-x) := by
    unfold r₃
    field_simp [ne_of_gt px]

  have f : a ≤ b*r₂ y B.L+c*r₃ x y B.L := by
    apply le_of_mul_le_mul_right _ (mul_pos px v.hw)
    unfold r₂
    linarith only [v.cost, congrArg (fun z : ℝ => z*c*W i x y) eq,
      mul_le_mul_of_nonneg_right p (mul_nonneg (le_of_lt px) v.hb),
      mul_le_mul_of_nonneg_right p (mul_nonneg (le_of_lt px) v.hc)]
  linarith only [mul_le_mul_of_nonneg_right s.vo v.ha,
    mul_le_mul_of_nonneg_right f s.hv,
    mul_le_mul_of_nonneg_right s.c2 v.hb,
    mul_le_mul_of_nonneg_right s.c3 v.hc,
    mul_le_mul_of_nonneg_right v.eta s.hn]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
theorem smallCap (s : Side x y o g A B) (hy : y ≤ 11/50) :
    A.L ≤ 3/4 := by
  have h := mul_le_mul_of_nonneg_right hy s.hl
  have h' := s.cap
  unfold t d at h'
  linarith only [h', h, hy]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
theorem smallOne (s : Side x y o g A B) (r : Side y x o g B A)
    (hx : x ≤ 11/50) (hy : y ≤ 11/50) :
    d-3*t+2*y-x-3*x*y+4*A.e-4*B.e-2*A.j+2*B.j ≤
      (11/6-4*y/5)*(t+y)+6*Y x y/5 := by
  have l := smallCap s hy
  have u := smallCap r hx
  have h : (1-y)*A.L ≤ (11/6-4*y/5)*(t+y) := by
    have h1 : (45/4-6*y)*A.L ≤ 144*(t+y)/7 := by
      linarith only [s.upd, mul_le_mul_of_nonneg_right u s.hl]
    have h2 : 144/7*(1-y) ≤ (45/4-6*y)*(11/6-4*y/5) := by
      linarith only [sq_nonneg y, s.hy]
    have h3 : 0 ≤ t+y := by unfold t d; linarith only [s.hy]
    have h4 : 0 ≤ 1-y := by linarith only [hy]
    have h5 : 0 < 45/4-6*y := by linarith only [hy]
    apply le_of_mul_le_mul_left _ h5
    linarith only [mul_le_mul_of_nonneg_right h1 h4,
      mul_le_mul_of_nonneg_right h2 h3]
  have h6 : (5/3)*A.V ≤ A.z+Y x y+3*H x y*A.n := by
    apply le_trans _ s.c2
    apply mul_le_mul_of_nonneg_right _ s.hv
    unfold r₂
    linarith only [hy, u]
  have h7 : 18*H x y/5 ≤ 6-5*x-A.L := by
    have h8 : 0 ≤ 2-y := by linarith only [hy]
    unfold H t d
    linarith only [hy, hx, l, mul_nonneg s.hx h8]
  linarith only [s.low, h, h6, s.vo, s.hz, mul_le_mul_of_nonneg_right h7 s.hn,
    s.hk]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
theorem lowFalse (s : Side x y o g A B) (r : Side y x o g B A)
    (hd : x-y ≤ t) (ho : y ≤ x) (hn : (x+y)/2 ≤ 4/25) : False := by
  unfold t d at hd
  have hx : x ≤ 11/50 := by linarith only [hd,hn]
  have hy : y ≤ 11/50 := by linarith only [ho,hx]
  have p := smallOne s r hx hy
  have q := smallOne r s hy hx
  have ns : 0 ≤ 4/25+(x+y)/2 := by linarith only [s.hx,s.hy]
  unfold Y t d at p q
  linarith only [p,q,hn,mul_nonneg (sub_nonneg.mpr hn) ns,sq_nonneg (x-y)]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
theorem takeLarger {l a f k m : ℝ} (_hl : 0 ≤ l) (_hu : l ≤ 1)
    (ha : a ≤ 1-l/2) (hf : f ≤ 1-l/2) (hs : a+f ≤ 1)
    (hk : 0 ≤ k) (hm : 0 ≤ m) :
    a*k+f*m ≤ (1-l)*max k m+l*(k+m)/2 := by
  rcases le_total k m with h|h
  · rw [max_eq_right h]
    linarith only [mul_le_mul_of_nonneg_right hs hk,
      mul_le_mul_of_nonneg_right hf (sub_nonneg.mpr h)]
  · rw [max_eq_left h]
    linarith only [mul_le_mul_of_nonneg_right hs hm,
      mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr h)]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
theorem dropZ {l a b c f h j z u : ℝ}
    (hz : 0 ≤ z) (hu : 0 ≤ u)
    (p : a+b+c ≤ 1+l/2) (q : f+h+j ≤ 1+l/2)
    (t₀ : b+c+h+j ≤ 2+l-2*(a+f)) :
    (a+b+c)*z+(f+h+j)*u ≤ (1+l/2-(a+f))*(z+u)+(a+f)*max z u := by
  rcases le_total z u with w|w
  · rw [max_eq_right w]
    linarith only [mul_le_mul_of_nonneg_right t₀ hz,
      mul_le_mul_of_nonneg_right q (sub_nonneg.mpr w)]
  · rw [max_eq_left w]
    linarith only [mul_le_mul_of_nonneg_right t₀ hu,
      mul_le_mul_of_nonneg_right p (sub_nonneg.mpr w)]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
theorem noCert (s : Side x y o g A B) (r : Side y x o g B A)
    (hg : g=o+A.P+B.P-x*y) (pass : Cert x y) : False := by
  obtain ⟨i,l,a,b,c,f,h,j,hl,hu,hs,ht,p,q,gt⟩ := pass
  have sw : R o g B A = R o g A B := by unfold R; ring
  have de : D y x = D x y := by unfold D; ring
  have m : D x y+(1-x)*A.n+(1-y)*B.n+max A.k B.k ≤ R o g A B := by
    have n := r.one
    rw [sw,de] at n
    rcases le_total A.k B.k with z|z
    · rw [max_eq_right z]
      linarith only [n]
    · rw [max_eq_left z]
      exact s.one
  have w : D x y+1-d-(x+y)/2+x*y/2+(2-5*x/2)*A.n+
      (2-5*y/2)*B.n+(A.k+B.k)/2 ≤ 3*R o g A B/2 := by
    have n := r.two
    rw [sw,de] at n
    have e : R o g A B = g+o-A.j-B.j := rfl
    linarith only [n,s.two,hg,e]
  have u : R o g A B ≤ x*y-A.z-B.z := by
    unfold R
    linarith only [s.pz,r.pz,hg]
  have v : R o g A B ≤ o-max A.z B.z := by
    have n := r.gz
    rw [sw] at n
    rcases le_total A.z B.z with z|z
    · rw [max_eq_right z]
      exact s.gz
    · rw [max_eq_left z]
      exact n
  have a₁ := takeLarger hl hu p.ka q.ka hs s.hk r.hk
  have a₂ := dropZ s.hz r.hz p.za q.za ht
  have a₃ : 0 ≤ 1+l/2-(a+f) := by linarith only [hl,hs]
  have a₄ := charge s r p
  have a₅ := charge r s q
  unfold D at m w
  linarith only [gt, a₁, a₂, a₄, a₅,
    mul_le_mul_of_nonneg_right m (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_right w hl, mul_le_mul_of_nonneg_right u a₃,
    mul_le_mul_of_nonneg_right v (add_nonneg p.ha q.ha)]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
theorem band1 (u v : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ 1) :
    Cert (4/25+(1/3-4/25)*u+v/16) (4/25+(1/3-4/25)*u-v/16) := by
  have huu : 0 ≤ 1-u := sub_nonneg.mpr hu'
  have hvv : 0 ≤ 1-v := sub_nonneg.mpr hv'
  refine ⟨true,
    ((1-u)*100+u*64)/100,
    ((1-u)*(49+1*v)+u*(50+17*v))/100,
    0,
    ((1-u)*(20+0*v)+u*(32+10*v))/100,
    ((1-u)*(49+(-1)*v)+u*(50+(-17)*v))/100,
    0,
    ((1-u)*(20+0*v)+u*(32+(-10)*v))/100,
    ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have ht : (0 : ℝ) ≤
        (1-u)*(25) +
        u*(16) := by positivity
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 25 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        u*(9) := by positivity
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 25 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)*((1-v) + v) := by positivity
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 50 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)*(16*(1-v) + 16*v) := by positivity
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 25 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)*(49*(1-v) + 50*v) +
        u*(50*(1-v) + 67*v) := by positivity
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 100 by norm_num) using 1; ring
  · norm_num [W,U,H,Y,t,d]
  · have ht : (0 : ℝ) ≤
        (1-u)*(10*(1-v) + 10*v) +
        u*(16*(1-v) + 21*v) := by positivity
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 50 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)*((1-v)) +
        u*(18*(1-v) + v) := by positivity
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 100 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)*(81*(1-v) + 80*v) +
        u*(50*(1-v) + 23*v) := by positivity
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 100 by norm_num) using 1; ring
  · have ht : (0 : ℝ) <
        (1-u)^2*(7291648*(1-v)^2 + 15003296*v*(1-v) + 7672273*v^2) +
        u*(1-u)*(6988800*(1-v)^2 + 14817600*v*(1-v) + 7750050*v^2) +
        u^2*(420000*v*(1-v) + 380625*v^2) +
        (25077920/1) := by positivity
    simp only [W, t, d, ↓reduceIte]
    apply sub_pos.mp
    convert div_pos ht (show (0 : ℝ) < 240000 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)^5*(12808058296320*(1-v)^5 + 64880945452800*v*(1-v)^4 + 131297593968000*v^2*(1-v)^3 + 132703364525400*v^3*(1-v)^2 + 66999061695150*v^4*(1-v) + 13520403981270*v^5) +
        u*(1-u)^4*(130935797010432*(1-v)^5 + 718998329003520*v*(1-v)^4 + 1566016201349760*v^2*(1-v)^3 + 1693116697182480*v^3*(1-v)^2 + 909514308777600*v^4*(1-v) + 194352388373667*v^5) +
        u^2*(1-u)^3*(285664063938560*(1-v)^5 + 1593421225536000*v*(1-v)^4 + 3518423022678400*v^2*(1-v)^3 + 3850370841054800*v^3*(1-v)^2 + 2090881704338100*v^4*(1-v) + 451181154051760*v^5) +
        u^3*(1-u)^2*(233512788602880*(1-v)^5 + 1312137277388800*v*(1-v)^4 + 2919751750326400*v^2*(1-v)^3 + 3220464039475200*v^3*(1-v)^2 + 1762716635137000*v^4*(1-v) + 383386501733530*v^5) +
        u^4*(1-u)*(66455422617600*(1-v)^5 + 376543010912000*v*(1-v)^4 + 848394037472000*v^2*(1-v)^3 + 950043972495000*v^3*(1-v)^2 + 528837149852750*v^4*(1-v) + 117104056222850*v^5) +
        u^5*(557573734400*(1-v)^5 + 4168160064000*v*(1-v)^4 + 13394895712000*v^2*(1-v)^3 + 20716658846000*v^3*(1-v)^2 + 15142092765000*v^4*(1-v) + 4210850723275*v^5) := by positivity
    simp only [W, U, t, d, ↓reduceIte]
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 5760000000000 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)^3*(13426560*(1-v)^3 + 40729680*v*(1-v)^2 + 41235930*v^2*(1-v) + 13932810*v^3) +
        u*(1-u)^2*(26029056*(1-v)^3 + 76736448*v*(1-v)^2 + 76938228*v^2*(1-v) + 26258961*v^3) +
        u^2*(1-u)*(13712000*(1-v)^3 + 37933200*v*(1-v)^2 + 37666650*v^2*(1-v) + 13501700*v^3) +
        u^3*(849920*(1-v)^3 + 931360*v*(1-v)^2 + 752960*v^2*(1-v) + 699645*v^3) := by positivity
    simp only [H, t, d]
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 14400000 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)*(49*(1-v) + 48*v) +
        u*(50*(1-v) + 33*v) := by positivity
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 100 by norm_num) using 1; ring
  · norm_num [W,U,H,Y,t,d]
  · have ht : (0 : ℝ) ≤
        (1-u)*(10*(1-v) + 10*v) +
        u*(16*(1-v) + 11*v) := by positivity
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 50 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)*((1-v) + 2*v) +
        u*(18*(1-v) + 35*v) := by positivity
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 100 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)*(81*(1-v) + 82*v) +
        u*(50*(1-v) + 77*v) := by positivity
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 100 by norm_num) using 1; ring
  · have ht : (0 : ℝ) <
        (1-u)^2*(7751023*(1-v)^2 + 15082046*v*(1-v) + 7291648*v^2) +
        u*(1-u)*(7907550*(1-v)^2 + 14975100*v*(1-v) + 6988800*v^2) +
        u^2*(459375*(1-v)^2 + 498750*v*(1-v)) +
        (24618545/1) := by positivity
    simp only [W, t, d, ↓reduceIte]
    apply sub_pos.mp
    convert div_pos ht (show (0 : ℝ) < 240000 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)^5*(12808058296320*(1-v)^5 + 63199637510400*v*(1-v)^4 + 124572362198400*v^2*(1-v)^3 + 122584172121000*v^3*(1-v)^2 + 60211140425550*v^4*(1-v) + 11807751288870*v^5) +
        u*(1-u)^4*(130935797010432*(1-v)^5 + 590359641100800*v*(1-v)^4 + 1051461449738880*v^2*(1-v)^3 + 921884375666160*v^3*(1-v)^2 + 396159168966720*v^4*(1-v) + 66311291527197*v^5) +
        u^2*(1-u)^3*(285664063938560*(1-v)^5 + 1263219413849600*v*(1-v)^4 + 2197615775932800*v^2*(1-v)^3 + 1871182997236400*v^3*(1-v)^2 + 774120510192500*v^4*(1-v) + 122993509290360*v^5) +
        u^3*(1-u)^2*(233512788602880*(1-v)^5 + 1022990608640000*v*(1-v)^4 + 1763165075331200*v^2*(1-v)^3 + 1487774893382400*v^3*(1-v)^2 + 610511692941800*v^4*(1-v) + 96417410322230*v^5) +
        u^4*(1-u)*(66455422617600*(1-v)^5 + 288011215264000*v*(1-v)^4 + 494266854880000*v^2*(1-v)^3 + 419721799857000*v^3*(1-v)^2 + 176447169760750*v^4*(1-v) + 29432002449850*v^5) +
        u^5*(557573734400*(1-v)^5 + 1407577280000*v*(1-v)^4 + 2352564576000*v^2*(1-v)^3 + 4222772642000*v^3*(1-v)^2 + 4238982629000*v^4*(1-v) + 1517663595525*v^5) := by positivity
    simp only [W, U, t, d, ↓reduceIte]
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 5760000000000 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)^3*(13426560*(1-v)^3 + 39829680*v*(1-v)^2 + 39435930*v^2*(1-v) + 13032810*v^3) +
        u*(1-u)^2*(26029056*(1-v)^3 + 79437888*v*(1-v)^2 + 82341108*v^2*(1-v) + 28904151*v^3) +
        u^2*(1-u)*(13712000*(1-v)^3 + 44338800*v*(1-v)^2 + 50477850*v^2*(1-v) + 19794800*v^3) +
        u^3*(849920*(1-v)^3 + 4168160*v*(1-v)^2 + 7226560*v^2*(1-v) + 3880195*v^3) := by positivity
    simp only [H, t, d]
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 14400000 by norm_num) using 1; ring
  · have ht : (0 : ℝ) <
        (1-u)^3*(55520*(1-v)^3 + 166560*v*(1-v)^2 + 1882185*v^2*(1-v) + 1771145*v^3) +
        u*(1-u)^2*(399744*(1-v)^3 + 1199232*v*(1-v)^2 + 7539732*v^2*(1-v) + 6740244*v^3) +
        u^2*(1-u)*(127904*(1-v)^3 + 383712*v*(1-v)^2 + 9477837*v^2*(1-v) + 9222029*v^3) +
        u^3*(4469250*v^2*(1-v) + 4469250*v^3) +
        (49600/1) := by positivity
    simp only [Y, t, d]
    apply sub_pos.mp
    convert div_pos ht (show (0 : ℝ) < 360000000 by norm_num) using 1; ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
theorem band2 (u v : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ 1) :
    Cert (1/3+(7/20-1/3)*u+v/16) (1/3+(7/20-1/3)*u-v/16) := by
  have huu : 0 ≤ 1-u := sub_nonneg.mpr hu'
  have hvv : 0 ≤ 1-v := sub_nonneg.mpr hv'
  refine ⟨true,
    ((1-u)*54+u*24)/200,
    ((1-u)*(86+20*v)+u*(78+11*v))/200,
    ((1-u)*(0+0*v)+u*(18+(-18)*v))/200,
    ((1-u)*(55+11*v)+u*(38+22*v))/200,
    ((1-u)*(86+(-20)*v)+u*(78+(-11)*v))/200,
    ((1-u)*(0+0*v)+u*(18+18*v))/200,
    ((1-u)*(55+(-11)*v)+u*(38+(-22)*v))/200,
    ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have ht : (0 : ℝ) ≤
        (1-u)*(27) +
        u*(12) := by positivity
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 100 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)*(73) +
        u*(88) := by positivity
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 100 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)*(7*(1-v) + 7*v) +
        u*(11*(1-v) + 11*v) := by positivity
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 50 by norm_num) using 1; ring
  · norm_num [W,U,H,Y,t,d]; ring_nf; linarith
  · have ht : (0 : ℝ) ≤
        (1-u)*(86*(1-v) + 106*v) +
        u*(78*(1-v) + 89*v) := by positivity
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 200 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        u*(9*(1-v)) := by positivity
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 100 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)*(55*(1-v) + 66*v) +
        u*(38*(1-v) + 60*v) := by positivity
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 200 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)*(87*(1-v) + 67*v) +
        u*(110*(1-v) + 99*v) := by positivity
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 200 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)*(86*(1-v) + 55*v) +
        u*(78*(1-v) + 63*v) := by positivity
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 200 by norm_num) using 1; ring
  · have ht : (0 : ℝ) <
        (1-u)^2*(26768*(1-v)^2 + 70336*v*(1-v) + 41993*v^2) +
        u*(1-u)*(26656*(1-v)^2 + 86912*v*(1-v) + 57106*v^2) +
        u^2*(16800*v*(1-v) + 15225*v^2) +
        (4881744/5) := by positivity
    simp only [W, t, d, ↓reduceIte]
    apply sub_pos.mp
    convert div_pos ht (show (0 : ℝ) < 9600 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)^5*(56604052480*(1-v)^5 + 321532164096*v*(1-v)^4 + 943229331584*v^2*(1-v)^3 + 1465724022976*v^3*(1-v)^2 + 1105747210809*v^4*(1-v) + 318421860926*v^5) +
        u*(1-u)^4*(226897369088*(1-v)^5 + 1160784470016*v*(1-v)^4 + 3873196125184*v^2*(1-v)^3 + 6921686174336*v^3*(1-v)^2 + 5735913788994*v^4*(1-v) + 1754015045164*v^5) +
        u^2*(1-u)^3*(371316068352*(1-v)^5 + 1718491700224*v*(1-v)^4 + 6911352321376*v^2*(1-v)^3 + 14135233418304*v^3*(1-v)^2 + 12558923800366*v^4*(1-v) + 3988806165316*v^5) +
        u^3*(1-u)^2*(315344805888*(1-v)^5 + 1385136121856*v*(1-v)^4 + 6876023644544*v^2*(1-v)^3 + 15472500749376*v^3*(1-v)^2 + 14284048398104*v^4*(1-v) + 4618701352304*v^5) +
        u^4*(1-u)*(141375804672*(1-v)^5 + 650633255424*v*(1-v)^4 + 3795412538976*v^2*(1-v)^3 + 8898276463104*v^3*(1-v)^2 + 8306702948241*v^4*(1-v) + 2695033401486*v^5) +
        u^5*(27053526528*(1-v)^5 + 144735363072*v*(1-v)^4 + 900772003008*v^2*(1-v)^3 + 2105044471872*v^3*(1-v)^2 + 1951410473118*v^4*(1-v) + 629544761460*v^5) := by positivity
    simp only [W, U, t, d, ↓reduceIte]
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 921600000000 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)^3*(257600*(1-v)^3 + 1381120*v*(1-v)^2 + 5268815*v^2*(1-v) + 4207170*v^3) +
        u*(1-u)^2*(720256*(1-v)^3 + 3042752*v*(1-v)^2 + 13781986*v^2*(1-v) + 11646240*v^3) +
        u^2*(1-u)*(812112*(1-v)^3 + 2372544*v*(1-v)^2 + 12185127*v^2*(1-v) + 10812570*v^3) +
        u^3*(351936*(1-v)^3 + 718272*v*(1-v)^2 + 3679236*v^2*(1-v) + 3375900*v^3) := by positivity
    simp only [H, t, d]
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 57600000 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)*(86*(1-v) + 66*v) +
        u*(78*(1-v) + 67*v) := by positivity
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 200 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        u*(9*(1-v) + 18*v) := by positivity
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 100 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)*(55*(1-v) + 44*v) +
        u*(38*(1-v) + 16*v) := by positivity
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 200 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)*(87*(1-v) + 107*v) +
        u*(110*(1-v) + 121*v) := by positivity
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 200 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)*(86*(1-v) + 117*v) +
        u*(78*(1-v) + 93*v) := by positivity
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 200 by norm_num) using 1; ring
  · have ht : (0 : ℝ) <
        (1-u)^2*(45143*(1-v)^2 + 73486*v*(1-v) + 26768*v^2) +
        u*(1-u)*(63406*(1-v)^2 + 93212*v*(1-v) + 26656*v^2) +
        u^2*(18375*(1-v)^2 + 19950*v*(1-v)) +
        (4789869/5) := by positivity
    simp only [W, t, d, ↓reduceIte]
    apply sub_pos.mp
    convert div_pos ht (show (0 : ℝ) < 9600 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)^5*(56604052480*(1-v)^5 + 244508360704*v*(1-v)^4 + 635134118016*v^2*(1-v)^3 + 1005204226624*v^3*(1-v)^2 + 800898045241*v^4*(1-v) + 242826175284*v^5) +
        u*(1-u)^4*(226897369088*(1-v)^5 + 1108189220864*v*(1-v)^4 + 3662815128576*v^2*(1-v)^3 + 6610452823424*v^3*(1-v)^2 + 5534209080386*v^4*(1-v) + 1704801127512*v^5) +
        u^2*(1-u)^3*(371316068352*(1-v)^5 + 1994668983296*v*(1-v)^4 + 8016061453664*v^2*(1-v)^3 + 15794365172736*v^3*(1-v)^2 + 13667769044654*v^4*(1-v) + 4265173316888*v^5) +
        u^3*(1-u)^2*(315344805888*(1-v)^5 + 1768311937024*v*(1-v)^4 + 8408726905216*v^2*(1-v)^3 + 17767958664384*v^3*(1-v)^2 + 15809557706776*v^4*(1-v) + 4996437441472*v^5) +
        u^4*(1-u)*(141375804672*(1-v)^5 + 763124791296*v*(1-v)^4 + 4245378682464*v^2*(1-v)^3 + 9569065014336*v^3*(1-v)^2 + 8748347763729*v^4*(1-v) + 2802460617108*v^5) +
        u^5*(27053526528*(1-v)^5 + 125799902208*v*(1-v)^4 + 825030159552*v^2*(1-v)^3 + 1990220954688*v^3*(1-v)^2 + 1873247125662*v^4*(1-v) + 609221361096*v^5) := by positivity
    simp only [W, U, t, d, ↓reduceIte]
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 921600000000 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)^3*(257600*(1-v)^3 + 164480*v*(1-v)^2 + 2835535*v^2*(1-v) + 2866780*v^3) +
        u*(1-u)^2*(720256*(1-v)^3 + 1278784*v*(1-v)^2 + 10254050*v^2*(1-v) + 9508772*v^3) +
        u^2*(1-u)*(812112*(1-v)^3 + 2500128*v*(1-v)^2 + 12440295*v^2*(1-v) + 10564404*v^3) +
        u^3*(351936*(1-v)^3 + 1393344*v*(1-v)^2 + 5029380*v^2*(1-v) + 3924972*v^3) := by positivity
    simp only [H, t, d]
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 57600000 by norm_num) using 1; ring
  · have ht : (0 : ℝ) <
        (1-u)^3*(1300*(1-v)^3 + 3900*v*(1-v)^2 + 1349385*v^2*(1-v) + 1346785*v^3) +
        u*(1-u)^2*(3619260*v^2*(1-v) + 3619260*v^3) +
        u^2*(1-u)*(140064*(1-v)^3 + 420192*v*(1-v)^2 + 3601257*v^2*(1-v) + 3321129*v^3) +
        u^3*(138164*(1-v)^3 + 414492*v*(1-v)^2 + 1321782*v^2*(1-v) + 1045454*v^3) +
        (19660/1) := by positivity
    simp only [Y, t, d]
    apply sub_pos.mp
    convert div_pos ht (show (0 : ℝ) < 144000000 by norm_num) using 1; ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
theorem band3 (u v : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ 1) :
    Cert (7/20+(23/50-7/20)*u+v/16) (7/20+(23/50-7/20)*u-v/16) := by
  have huu : 0 ≤ 1-u := sub_nonneg.mpr hu'
  have hvv : 0 ≤ 1-v := sub_nonneg.mpr hv'
  refine ⟨false,
    ((1-u)*0+u*0)/100,
    ((1-u)*(36+17*v)+u*(33+17*v))/100,
    ((1-u)*(11+2*v)+u*(15+2*v))/100,
    ((1-u)*(16+4*v)+u*(10+4*v))/100,
    ((1-u)*(36+(-17)*v)+u*(33+(-17)*v))/100,
    ((1-u)*(11+(-2)*v)+u*(15+(-2)*v))/100,
    ((1-u)*(16+(-4)*v)+u*(10+(-4)*v))/100,
    ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · norm_num [W,U,H,Y,t,d]
  · have ht : (0 : ℝ) ≤
        (1-u)*(1) +
        u*(1) := by positivity
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 1 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)*(14*(1-v) + 14*v) +
        u*(17*(1-v) + 17*v) := by positivity
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 50 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)*((1-v) + v) +
        u*(9*(1-v) + 9*v) := by positivity
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 50 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)*(36*(1-v) + 53*v) +
        u*(33*(1-v) + 50*v) := by positivity
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 100 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)*(11*(1-v) + 13*v) +
        u*(15*(1-v) + 17*v) := by positivity
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 100 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)*(8*(1-v) + 10*v) +
        u*(5*(1-v) + 7*v) := by positivity
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 50 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)*(64*(1-v) + 47*v) +
        u*(67*(1-v) + 50*v) := by positivity
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 100 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)*(37*(1-v) + 14*v) +
        u*(42*(1-v) + 19*v) := by positivity
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 100 by norm_num) using 1; ring
  · have ht : (0 : ℝ) <
        (1-u)*(69*(1-v) + 44*v) +
        u*(25*(1-v)) +
        (191/1) := by positivity
    simp only [W, Bool.false_eq_true, ↓reduceIte]
    apply sub_pos.mp
    convert div_pos ht (show (0 : ℝ) < 400 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)^4*(15184000*(1-v)^4 + 51132800*v*(1-v)^3 + 161714900*v^2*(1-v)^2 + 217383025*v^3*(1-v) + 91991925*v^4) +
        u*(1-u)^3*(19998400*(1-v)^4 + 48989680*v*(1-v)^3 + 410178640*v^2*(1-v)^2 + 700269965*v^3*(1-v) + 320582605*v^4) +
        u^2*(1-u)^2*(14475200*(1-v)^4 + 30427360*v*(1-v)^3 + 555933780*v^2*(1-v)^2 + 999456905*v^3*(1-v) + 461725285*v^4) +
        u^3*(1-u)*(15519680*(1-v)^4 + 60412384*v*(1-v)^3 + 439206872*v^2*(1-v)^2 + 706994687*v^3*(1-v) + 314180519*v^4) +
        u^4*(7136640*(1-v)^4 + 32952944*v*(1-v)^3 + 139403392*v^2*(1-v)^2 + 195535762*v^3*(1-v) + 82323674*v^4) := by positivity
    simp only [W, U, d, Bool.false_eq_true, ↓reduceIte]
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 9600000000 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)^3*(13040*(1-v)^3 + 39200*v*(1-v)^2 + 889905*v^2*(1-v) + 879995*v^3) +
        u*(1-u)^2*(530320*(1-v)^3 + 1188480*v*(1-v)^2 + 3326625*v^2*(1-v) + 2717215*v^3) +
        u^2*(1-u)*(707712*(1-v)^3 + 1267600*v*(1-v)^2 + 2941439*v^2*(1-v) + 2430301*v^3) +
        u^3*(225280*(1-v)^3 + 222864*v*(1-v)^2 + 609263*v^2*(1-v) + 627929*v^3) := by positivity
    simp only [H, t, d]
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 16000000 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)*(36*(1-v) + 19*v) +
        u*(33*(1-v) + 16*v) := by positivity
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 100 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)*(11*(1-v) + 9*v) +
        u*(15*(1-v) + 13*v) := by positivity
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 100 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)*(8*(1-v) + 6*v) +
        u*(5*(1-v) + 3*v) := by positivity
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 50 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)*(64*(1-v) + 81*v) +
        u*(67*(1-v) + 84*v) := by positivity
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 100 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)*(37*(1-v) + 60*v) +
        u*(42*(1-v) + 65*v) := by positivity
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 100 by norm_num) using 1; ring
  · have ht : (0 : ℝ) <
        (1-u)*(44*(1-v) + 69*v) +
        u*(25*v) +
        (216/1) := by positivity
    simp only [W, Bool.false_eq_true, ↓reduceIte]
    apply sub_pos.mp
    convert div_pos ht (show (0 : ℝ) < 400 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)^4*(15184000*(1-v)^4 + 70339200*v*(1-v)^3 + 219334100*v^2*(1-v)^2 + 301770975*v^3*(1-v) + 137967075*v^4) +
        u*(1-u)^3*(19998400*(1-v)^4 + 110997520*v*(1-v)^3 + 596202160*v^2*(1-v)^2 + 992517235*v^3*(1-v) + 488814195*v^4) +
        u^2*(1-u)^2*(14475200*(1-v)^4 + 85374240*v*(1-v)^3 + 720774420*v^2*(1-v)^2 + 1322356295*v^3*(1-v) + 674730915*v^4) +
        u^3*(1-u)*(15519680*(1-v)^4 + 63745056*v*(1-v)^3 + 449204888*v^2*(1-v)^2 + 821513953*v^3*(1-v) + 422034441*v^4) +
        u^4*(7136640*(1-v)^4 + 24140176*v*(1-v)^3 + 112965088*v^2*(1-v)^2 + 195014958*v^3*(1-v) + 99428406*v^4) := by positivity
    simp only [W, U, d, Bool.false_eq_true, ↓reduceIte]
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 9600000000 by norm_num) using 1; ring
  · have ht : (0 : ℝ) ≤
        (1-u)^3*(13040*(1-v)^3 + 39040*v*(1-v)^2 + 889585*v^2*(1-v) + 847335*v^3) +
        u*(1-u)^2*(530320*(1-v)^3 + 1993440*v*(1-v)^2 + 4936545*v^2*(1-v) + 3424675*v^3) +
        u^2*(1-u)*(707712*(1-v)^3 + 2978672*v*(1-v)^2 + 6363583*v^2*(1-v) + 4043873*v^3) +
        u^3*(225280*(1-v)^3 + 1128816*v*(1-v)^2 + 2421167*v^2*(1-v) + 1501381*v^3) := by positivity
    simp only [H, t, d]
    apply sub_nonneg.mp
    convert div_nonneg ht (show (0 : ℝ) ≤ 16000000 by norm_num) using 1; ring
  · have ht : (0 : ℝ) <
        (1-u)^3*(220*(1-v)^3 + 660*v*(1-v)^2 + 428610*v^2*(1-v) + 428170*v^3) +
        u*(1-u)^2*(1299936*(1-v)^3 + 3899808*v*(1-v)^2 + 5271533*v^2*(1-v) + 2671661*v^3) +
        u^2*(1-u)*(1328756*(1-v)^3 + 3986268*v*(1-v)^2 + 5445868*v^2*(1-v) + 2788356*v^3) +
        u^3*(515825*v^2*(1-v) + 515825*v^3) +
        (20440/1) := by positivity
    simp only [Y, t, d]
    apply sub_pos.mp
    convert div_pos ht (show (0 : ℝ) < 40000000 by norm_num) using 1; ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
theorem chooseBand {p q : ℝ} (hlo : 4/25 ≤ (p+q)/2)
    (hhi : (p+q)/2 ≤ 23/50) (ho : q ≤ p) (hd : p-q ≤ t) : Cert p q := by
  have v0 : 0 ≤ 8*(p-q) := by linarith only [ho]
  have v1 : 8*(p-q) ≤ 1 := by unfold t d at hd; linarith only [hd]
  rcases le_total ((p+q)/2) (1/3) with h|h
  · let u := ((p+q)/2-4/25)*(75/13)
    have hu : 0 ≤ u := by dsimp [u]; linarith only [hlo]
    have iu : u ≤ 1 := by dsimp [u]; linarith only [h]
    have pass := band1 u (8*(p-q)) hu iu v0 v1
    have e : 4/25+(1/3-4/25)*u+8*(p-q)/16 = p := by dsimp [u]; ring
    have f : 4/25+(1/3-4/25)*u-8*(p-q)/16 = q := by dsimp [u]; ring
    rw [e,f] at pass
    exact pass
  rcases le_total ((p+q)/2) (7/20) with k|k
  · let u := ((p+q)/2-1/3)*60
    have hu : 0 ≤ u := by dsimp [u]; linarith only [h]
    have iu : u ≤ 1 := by dsimp [u]; linarith only [k]
    have pass := band2 u (8*(p-q)) hu iu v0 v1
    have e : 1/3+(7/20-1/3)*u+8*(p-q)/16 = p := by dsimp [u]; ring
    have f : 1/3+(7/20-1/3)*u-8*(p-q)/16 = q := by dsimp [u]; ring
    rw [e,f] at pass
    exact pass
  · let u := ((p+q)/2-7/20)*(100/11)
    have hu : 0 ≤ u := by dsimp [u]; linarith only [k]
    have iu : u ≤ 1 := by dsimp [u]; linarith only [hhi]
    have pass := band3 u (8*(p-q)) hu iu v0 v1
    have e : 7/20+(23/50-7/20)*u+8*(p-q)/16 = p := by dsimp [u]; ring
    have f : 7/20+(23/50-7/20)*u-8*(p-q)/16 = q := by dsimp [u]; ring
    rw [e,f] at pass
    exact pass

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
theorem conclude (s : Side x y o g A B) (r : Side y x o g B A)
    (hg : g=o+A.P+B.P-x*y) (ho : y ≤ x) (hd : x-y ≤ t)
    (hc : x+y-x*y ≤ d) : False := by
  rcases le_total ((x+y)/2) (4/25) with h|h
  · exact lowFalse s r hd ho h
  have e : (x+y)/2 ≤ 23/50 := by
    by_contra! n
    have a : 0 ≤ (x+y)/2-23/50 := by linarith only [n]
    have b : 0 ≤ 2-(x+y)/2-23/50 := by linarith only [s.ux,s.uy]
    unfold d at hc
    linarith only [hc, sq_nonneg (x-y), mul_nonneg a b]
  exact noCert s r hg (chooseBand h e ho hd)

end VizFour

open VizFour

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
theorem Conjectures.Vizing.TwoOrientationRealSystemExclusion : (by
  classical
  exact ∀ (p q : ℝ) (m : Fin 3 → Fin 3 → ℝ)
      (e j h η z ξ μ J L : Bool → ℝ) (K C T I : Bool → Fin 3 → ℝ),
    let d : ℝ := 1401/2000
    let t := 3*d-2
    let w := p*q
    let σ := fun (c : ℕ) (p q L : ℝ) =>
      if c = 1 then 1 - q else if c = 2 then 2 - 3*q/2 - L/2
      else if c = 3 then 3 - 2*q - 2*L/3 - (d-p)/(1-p)
      else 4 - 5*q/2 - 5*L/6 - 9*(d-p)/(4*(1-p))
    let den := fun (c : ℕ) (x s : ℝ) =>
      let b : ℝ := 7/(72*((c : ℝ)-1))
      (7/12)*(x-7/12)+(119/144-b)*(1-x)+b*s
    0 ≤ q → q ≤ p → p ≤ 251/500 → p-q ≤ t → p+q-w ≤ d →
    (∀ i k, 0 ≤ m i k) →
    (∀ b, 0 ≤ e b ∧ 0 ≤ j b ∧ 0 ≤ h b ∧ 0 ≤ η b ∧ 0 ≤ z b ∧
      0 ≤ ξ b ∧ 0 ≤ μ b ∧ 0 ≤ J b ∧ 0 ≤ L b ∧
      ∀ i, 0 ≤ K b i ∧ 0 ≤ C b i ∧ 0 ≤ T b i ∧ 0 ≤ I b i) →
    (∀ b : Bool,
      let x := if b then q else p
      let y := if b then p else q
      let M := fun i j : Fin 3 => if b then m j i else m i j
      let k := ∑ i, K b i
      let l := ∑ i, C b i
      let X := M 1 2 + M 2 2 - C b 1 - C b 2
      let F := M 2 1 + M 2 2 - K b 2
      (∑ i, M i 0) = y-w-e b+j b ∧
      (∑ i, M i 1) = w+2*e b-j b ∧
      (∑ i, M i 2) = d-y-e b ∧
      e b+j b+k+2*l+h b+(2-x)*η b ≤ t+x-y ∧
      z b+ξ b ≤ j b ∧
      (∑ i, T b i) = w-z b ∧
      (∀ i, I b i ≤ T b i ∧ I b i ≤ K b i ∧ T b i ≤ M i 1) ∧
      M 0 0+T b 0+T b 1 ≤ w ∧
      M 0 0+M 0 1-ξ b+T b 1 ≤ w ∧
      M 0 1+2*M 0 2-K b 0-C b 0 ≤ x-w+x*η b ∧
      μ b ≤ e b ∧ μ b ≤ j b ∧
      M 0 0+M 0 1+M 1 0-w ≤ μ b+ξ (!b) ∧
      J b ≤ z b+y*(t+y-x) ∧
      L b ≤ min (4*(t+y)/(2-y)) (2*(d-y)/(1-y)) ∧
      d-y+w+e b-j b-k-3*h b ≤ (1-y+η b)*L b ∧
      X+F ≥ (1-y)*(1-x)+(1-x)*η b+(1-y)*η (!b) ∧
      2*X+F ≥ (1-y)*(2-3*x)+(2-3*x)*η b+2*(1-y)*η (!b) ∧
      ∀ c : ℕ, 1 ≤ c → c ≤ 4 →
        let s := σ c x y (L (!b))
        let a := 2*(c : ℝ)-1
        let r := 2*s-1+y
        (2 ≤ c → L b * den c y s ≤ t+y) ∧
        r * (w-z b-(∑ i, I b i)) ≤ J b+a*d*η b ∧
        r * (T b 1+T b 2-I b 1-I b 2) ≤
          J b+a*(d+t+y-x*(2-y))*η b) → False) := by
  classical
  intro p q m e j h η z ξ μ J L K C T I
  dsimp only
  intro hq ho hp hd hc hm nonneg both
  have p0 := le_trans hq ho
  have qu := le_trans ho hp
  have aaa := both false
  have bbb := both true
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true,
    Fin.sum_univ_three] at aaa bbb
  obtain ⟨am0, am1, am2, abu, az, atot, ai, ao, aoo, arow, ame, amj,
    across, aJ, acap, atrim, aone, atwo, acs⟩ := aaa
  obtain ⟨ae0, aj0, ah0, an0, az0, ax0, amu0, aJ0, al0, avec⟩ := nonneg false
  have aup := (acs 2 (by decide) (by decide)).1 (by decide)
  have ac2 := (acs 2 (by decide) (by decide)).2.2
  have ac3 := (acs 3 (by decide) (by decide)).2.2
  norm_num at aup ac2 ac3
  obtain ⟨bm0, bm1, bm2, bbu, bz, btot, bi, bo, boo, brow, bme, bmj,
    bcross, bJ, bcap, btrim, bone, btwo, bcs⟩ := bbb
  obtain ⟨be0, bj0, bh0, bn0, bz0, bx0, bmu0, bJ0, bl0, bvec⟩ := nonneg true
  have bup := (bcs 2 (by decide) (by decide)).1 (by decide)
  have bc2 := (bcs 2 (by decide) (by decide)).2.2
  have bc3 := (bcs 3 (by decide) (by decide)).2.2
  norm_num at bup bc2 bc3
  let A : S := ⟨e false, j false, z false, η false, K false 2, L false, m 0 1,
    T false 1+T false 2-I false 1-I false 2⟩
  let B : S := ⟨e true, j true, z true, η true, K true 2, L true, m 1 0,
    T true 1+T true 2-I true 1-I true 2⟩
  let g := m 0 0+m 0 1+m 1 0-p*q
  have aside : Side p q (m 0 0) g A B := by
    have lt2 : 0 < 2-q := by linarith only [qu]
    have lt1 : 0 < 1-q := by linarith only [qu]
    have cu := (le_div_iff₀ lt2).mp (le_trans acap (min_le_left _ _))
    have cv := (le_div_iff₀ lt1).mp (le_trans acap (min_le_right _ _))
    refine ⟨p0, hq, hp, qu, az0, an0, (avec 2).1, al0,
      ?_, ?_, cu, cv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [A, B]
      linarith only [(ai 1).1, (ai 2).1]
    · dsimp only [A, B]
      linarith only [ao, atot, (ai 1).1, (ai 2).2.1]
    · norm_num [A, B, t, d]; linarith only [aup]
    · norm_num [A, B, r₂, Y, H, t, d] at aJ ⊢
      linarith only [ac2, aJ]
    · norm_num [A, B, r₃, Y, H, t, d] at aJ ⊢
      linarith only [ac3, aJ]
    · dsimp only [A, B, R, g]
      linarith only [across, amj, bz]
    · dsimp only [A, B]
      linarith only [aoo, az, (avec 1).2.2.1]
    · dsimp only [A, B, t, d]
      linarith only [abu, atrim, arow, aoo, az, ax0, bm0, bj0,
        (avec 1).2.2.1, (avec 1).1, (avec 0).2.1,
        (avec 1).2.1, (avec 2).2.1]
    · dsimp only [A, B, R, D, g, d]
      linarith only [aone, am0, bm0, am2, bm2,
        (avec 1).2.1, (avec 2).2.1]
    · dsimp only [A, B, R, D, g, d]
      linarith only [atwo, am0, bm0, am2, bm2,
        (avec 1).2.1, (avec 2).2.1]
  have bside : Side q p (m 0 0) g B A := by
    have lt2 : 0 < 2-p := by linarith only [hp]
    have lt1 : 0 < 1-p := by linarith only [hp]
    have cu := (le_div_iff₀ lt2).mp (le_trans bcap (min_le_left _ _))
    have cv := (le_div_iff₀ lt1).mp (le_trans bcap (min_le_right _ _))
    refine ⟨hq, p0, qu, hp, bz0, bn0, (bvec 2).1, bl0,
      ?_, ?_, cu, cv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [A, B]
      linarith only [(bi 1).1, (bi 2).1]
    · dsimp only [A, B]
      linarith only [bo, btot, (bi 1).1, (bi 2).2.1]
    · norm_num [A, B, t, d]; linarith only [bup]
    · norm_num [A, B, r₂, Y, H, t, d] at bJ ⊢
      linarith only [bc2, bJ]
    · norm_num [A, B, r₃, Y, H, t, d] at bJ ⊢
      linarith only [bc3, bJ]
    · dsimp only [A, B, R, g]
      linarith only [bcross, bmj, az]
    · dsimp only [A, B]
      linarith only [boo, bz, (bvec 1).2.2.1]
    · dsimp only [A, B, t, d]
      linarith only [bbu, btrim, brow, boo, bz, bx0, am0, aj0,
        (bvec 1).2.2.1, (bvec 1).1, (bvec 0).2.1,
        (bvec 1).2.1, (bvec 2).2.1]
    · dsimp only [A, B, R, D, g, d]
      linarith only [bone, bm0, am0, bm2, am2,
        (bvec 1).2.1, (bvec 2).2.1]
    · dsimp only [A, B, R, D, g, d]
      linarith only [btwo, bm0, am0, bm2, am2,
        (bvec 1).2.1, (bvec 2).2.1]
  exact conclude aside bside rfl ho hd hc
