import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.SineGrid

/-!
Sub1. A fully quantitative B transform with both crossing endpoints.
For live frequencies with R=A/a²≥16 take G²=N/U³, W²=a/R. The stationary
radius at p+w is G V/256 where t=sqrt(A/(p+w)), V=sqrt(t/(p+w)).
The main contribution is V·e(2 sqrt(A(p+w)))·Fresnel(G) if a≤t≤b.
Derivative bins at a and b cost at most 112 G W in total. The remaining
errors are summed before estimating the two signed circle/divisor tests.
All nonzero root terms have d N^(27/104)<n(4p+j)≤4N^(77/208)/d.
The final equivalence does NOT prove RootGridControl.
-/

/- FresnelCells -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


open MeasureTheory

def reach (G V : ℝ) := G*V/256
def chirp (t V x : ℝ) := e (((x-t)/V)^2)
def fresnel (G : ℝ) := ∫ x in -(G/256)..(G/256), e (x^2)

theorem chirp_continuous (t V : ℝ) : Continuous (chirp t V) := by
  unfold chirp e
  fun_prop

theorem chirp_integral {t G V : ℝ} (hv : 0 < V) :
    (∫ x in t-reach G V..t+reach G V, chirp t V x) = (V:ℂ)*fresnel G := by
  unfold chirp fresnel
  rw [intervalIntegral.integral_comp_sub_right (fun y => e ((y/V)^2)) t,
    intervalIntegral.integral_comp_div (fun y => e (y^2)) hv.ne']
  have hlo : (t-reach G V-t)/V = -(G/256) := by unfold reach;field_simp;ring
  have hhi : (t+reach G V-t)/V = G/256 := by unfold reach;field_simp;ring
  rw [hlo,hhi,Complex.real_smul]

theorem chirp_midpoint {G V t m x : ℝ}
    (hg : 1 ≤ G) (hv : 0 < V) (hgv : G ≤ 4*V)
    (hm : |m-t| ≤ reach G V) (hx : |x| ≤ 1/2) :
    ‖chirp t V (m+x) -
      (chirp t V m + (chirp t V m*((2*Real.pi*(2*(m-t)/V^2):ℝ):ℂ)*Complex.I)*(x:ℂ))‖
      ≤ 100*G^2/V^2 := by
  let z := 2*(m-t)*x/V^2
  let y := x^2/V^2
  have hg0 : 0 < G := by linarith
  have hz0 : |z| ≤ G/(256*V) := by
    unfold z
    rw [abs_div,abs_mul,abs_mul,abs_of_pos (sq_pos_of_pos hv),
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    refine (div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hm
      (by norm_num)) hx (abs_nonneg _) (by unfold reach; positivity))
      (sq_nonneg _)).trans_eq ?_
    unfold reach; field_simp
  have hz : 8*|z| ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hz0 (by norm_num : (0:ℝ) ≤ 8)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hgv,hv]
  have hz1 : z^2 ≤ G^2/V^2 := by
    rw [← sq_abs,← div_pow]
    apply pow_le_pow_left₀ (abs_nonneg _) _ 2
    exact hz0.trans (div_le_div_of_nonneg_left hg0.le hv (by linarith))
  have hy : |y| ≤ G^2/V^2 := by
    unfold y
    rw [abs_of_nonneg (by positivity),← sq_abs x]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
      (hx.trans (by linarith)) 2) (sq_nonneg _)
  let Z := ((2*Real.pi*z:ℝ):ℂ)*Complex.I
  have he : chirp t V (m+x) = chirp t V m * e z * e y := by
    unfold chirp z y
    rw [← e_add,← e_add]
    congr 1;ring
  have hh : chirp t V m*((2*Real.pi*(2*(m-t)/V^2):ℝ):ℂ)*Complex.I*(x:ℂ) =
      chirp t V m * Z := by
    unfold Z z
    push_cast;ring
  rw [he,hh,show chirp t V m*e z*e y - (chirp t V m + chirp t V m*Z) =
    chirp t V m*e z*(e y-1)+chirp t V m*(e z-1-Z) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_mul,show ‖chirp t V m‖ = 1 from norm_e _,norm_e,
    one_mul,one_mul,one_mul]
  refine ((add_le_add (phase_eight y) (e_remainder hz)).trans ?_)
  rw [mul_div_assoc]
  linarith only [hy,hz1,show 0 ≤ G^2/V^2 by positivity]

theorem chirp_unit {G V t m : ℝ}
    (hg : 1 ≤ G) (hv : 0 < V) (hgv : G ≤ 4*V)
    (hm : |m-t| ≤ reach G V) :
    ‖(∫ x in m-1/2..m+1/2, chirp t V x)-chirp t V m‖ ≤ 100*G^2/V^2 := by
  let c := chirp t V m*((2*Real.pi*(2*(m-t)/V^2):ℝ):ℂ)*Complex.I
  let f := fun x : ℝ => chirp t V (m+x) - (chirp t V m + c*(x:ℂ))
  have hc := chirp_continuous t V
  have hi : (∫ x in -(1/2:ℝ)..1/2, f x) =
      (∫ x in m-1/2..m+1/2, chirp t V x)-chirp t V m := by
    have hx : Continuous (fun x : ℝ => chirp t V (m+x)) :=
      hc.comp (continuous_const.add continuous_id)
    have hy : Continuous (fun x : ℝ => c*(x:ℂ)) := by fun_prop
    have hz : Continuous (fun x : ℝ => chirp t V m + c*(x:ℂ)) := by fun_prop
    unfold f
    rw [intervalIntegral.integral_sub (hx.intervalIntegrable _ _)
        (hz.intervalIntegrable _ _),
      intervalIntegral.integral_comp_add_left (chirp t V) m,
      intervalIntegral.integral_add ((continuous_const (y:=chirp t V m)).intervalIntegrable _ _) (hy.intervalIntegrable _ _),
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal (f:=fun x => x),integral_id]
    norm_num [sub_eq_add_neg]
  rw [← hi]
  have h : ‖∫ x in -(1/2:ℝ)..1/2, f x‖ ≤ (100*G^2/V^2)*|1/2-(-(1/2:ℝ))| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le (by norm_num : -(1/2:ℝ) ≤ 1/2)] at hx
    exact chirp_midpoint hg hv hgv hm (abs_le.mpr ⟨hx.1.le,hx.2⟩)
  norm_num at h
  exact h


def coreCells (G V t : ℝ) : Finset ℕ :=
  Ico ⌈t-reach G V⌉₊ ⌈t+reach G V⌉₊

theorem mem_coreCells {G V t : ℝ} {m : ℕ} :
    m ∈ coreCells G V t ↔ t-reach G V ≤ m ∧ (m:ℝ) < t+reach G V := by
  rw [coreCells,mem_Ico,Nat.ceil_le,Nat.lt_ceil]

theorem coreCells_card {G V t : ℝ} (hg : 1 ≤ G) (hv : 0 < V) (hgv : G ≤ 4*V)
    (ht : reach G V ≤ t) : ((coreCells G V t).card:ℝ) ≤ 6*G*V := by
  have hg0 : 0 < G := by linarith
  have hl : 0 ≤ reach G V := by unfold reach;positivity
  have hh : ⌈t-reach G V⌉₊ ≤ ⌈t+reach G V⌉₊ := Nat.ceil_mono (by linarith)
  rw [coreCells,Nat.card_Ico,Nat.cast_sub hh]
  have hi := Nat.ceil_lt_add_one (show 0 ≤ t+reach G V by linarith)
  have lo := Nat.le_ceil (t-reach G V)
  have hv1 := le_mul_of_one_le_left hv.le hg
  unfold reach at *
  linarith

theorem chirp_cutoff {t V l r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) :
    ‖(∫ x in (⌈l⌉₊:ℝ)-1/2..(⌈r⌉₊:ℝ)-1/2, chirp t V x) -
      (∫ x in l..r, chirp t V x)‖ ≤ 1 := by
  let l' := (⌈l⌉₊:ℝ)-1/2
  let r' := (⌈r⌉₊:ℝ)-1/2
  have hc := chirp_continuous t V
  have he : (∫ x in l'..r', chirp t V x) - (∫ x in l..r, chirp t V x) =
      (∫ x in l'..l, chirp t V x) + (∫ x in r..r', chirp t V x) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable l' l) (hc.intervalIntegrable l r'),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable l r) (hc.intervalIntegrable r r')]
    abel
  have hq (a b : ℝ) (ha : |b-a| ≤ 1/2) : ‖∫ x in a..b, chirp t V x‖ ≤ 1/2 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=a) (b:=b) (f:=chirp t V) (C:=1) (fun _ _ => (norm_e _).le)
    exact h.trans (by simpa using ha)
  rw [he]
  have h1 := hq l' l (by unfold l';rw [abs_le];constructor <;>
    linarith [Nat.le_ceil l,Nat.ceil_lt_add_one hl])
  have h2 := hq r r' (by unfold r';rw [abs_le];constructor <;>
    linarith [Nat.le_ceil r,Nat.ceil_lt_add_one hr])
  exact (norm_add_le _ _).trans (by linarith only [h1,h2])

theorem chirp_sum {G V t : ℝ}
    (hg : 1 ≤ G) (hv : 0 < V) (hgv : G ≤ 4*V) (ht : reach G V ≤ t) :
    ‖(∑ m ∈ coreCells G V t, chirp t V m) - (V:ℂ)*fresnel G‖ ≤
      600*G^3/V + 1 := by
  let l := t-reach G V
  let r := t+reach G V
  have hg0 : 0 < G := by linarith
  have hL : 0 ≤ reach G V := by unfold reach;positivity
  have hl : 0 ≤ l := sub_nonneg.mpr ht
  have hr : 0 ≤ r := by unfold r;linarith
  have hle : ⌈l⌉₊ ≤ ⌈r⌉₊ := Nat.ceil_mono (by unfold l r;linarith)
  let I := fun m:ℕ => ∫ x in (m:ℝ)-1/2..(m:ℝ)+1/2, chirp t V x
  have hi : ∑ m ∈ coreCells G V t, I m =
      ∫ x in (⌈l⌉₊:ℝ)-1/2..(⌈r⌉₊:ℝ)-1/2, chirp t V x := by
    have h := intervalIntegral.sum_integral_adjacent_intervals_Ico
      (a:=fun m => (m:ℝ)-1/2) (μ:=volume) hle
      (fun _ _ => (chirp_continuous t V).intervalIntegrable _ _)
    refine Eq.trans ?_ h
    refine sum_congr rfl fun m _ => ?_
    dsimp only [I]
    rw [Nat.cast_succ,show (m:ℝ)+1-1/2 = m+1/2 by ring]
  rw [← dist_eq_norm]
  refine (dist_triangle _ (∑ m ∈ coreCells G V t, I m) _).trans (add_le_add ?_ ?_)
  · rw [dist_eq_norm,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _m ∈ coreCells G V t, 100*G^2/V^2 := by
        refine sum_le_sum fun m hm => ?_
        rw [norm_sub_rev]
        obtain ⟨h1,h2⟩ := mem_coreCells.mp hm
        exact chirp_unit hg hv hgv (abs_le.mpr ⟨by linarith,by linarith⟩)
      _ = ((coreCells G V t).card:ℝ)*(100*G^2/V^2) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := (mul_le_mul_of_nonneg_right (coreCells_card hg hv hgv ht)
          (by positivity : 0 ≤ 100*G^2/V^2)).trans_eq (by field_simp; ring)
  · rw [dist_eq_norm,hi,← chirp_integral hv]
    exact chirp_cutoff hl hr

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- StationGeometry -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


/-- A dyadic reciprocal block with derivative scale R and stationary scale W. -/
structure ReciprocalChart (a b : ℕ) (A w G W R : ℝ) : Prop where
  hlo : 1 ≤ a
  hmid : a ≤ b
  hhi : b ≤ 2*a
  hw : 0 ≤ w
  hw' : w ≤ 1
  hr : 16 ≤ R
  hg : 1 ≤ G
  hgw : G ≤ W
  hwid : (a:ℝ) = R*W^2
  hval : A = R*(a:ℝ)^2

def harmonics (R w : ℝ) : Finset ℕ :=
  (Icc 1 ⌊2*R⌋₊).filter (fun p => R/8 ≤ p+w ∧ p+w ≤ 2*R)

def turn (A w : ℝ) (p : ℕ) : ℝ := Real.sqrt (A/((p:ℝ)+w))

def localWidth (A w : ℝ) (p : ℕ) : ℝ := Real.sqrt (turn A w p/((p:ℝ)+w))

def slopeIndex (A w : ℝ) (m : ℕ) := ⌊A/(m:ℝ)^2-w+1/2⌋₊

structure Stationary (a : ℕ) (A G W R r t V : ℝ) : Prop where
  ha : (0:ℝ)<a
  hR : 16 ≤ R
  hG : 1 ≤ G
  hGW : G ≤ W
  hr : 1 ≤ r
  hrt : A = r*t^2
  hVt : t = r*V^2
  ht0 : (a:ℝ)/2 ≤ t
  ht1 : t ≤ 4*(a:ℝ)
  hv0 : W/4 ≤ V
  hv1 : V ≤ 8*W
  hwid : (a:ℝ) = R*W^2

namespace ReciprocalChart
variable {a b : ℕ} {A w G W R : ℝ} (c : ReciprocalChart a b A w G W R)
include c

theorem scale_pos : 0 < A ∧ 0 < G ∧ 0 < W ∧ 0 < R ∧ (0:ℝ)<a := by
  have hr : 0 < R := by linarith [c.hr]
  have ha : (0:ℝ)<a := by exact_mod_cast c.hlo
  rw [c.hval]
  exact ⟨by positivity,by linarith [c.hg],by linarith [c.hg,c.hgw],hr,ha⟩

theorem harmonics_card : ((harmonics R w).card:ℝ) ≤ 2*R := by
  have hr := c.scale_pos.2.2.2.1
  refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
  rw [Nat.card_Icc,Nat.add_sub_cancel]
  exact Nat.floor_le (by positivity)

theorem station {p : ℕ} (hp : p ∈ harmonics R w) :
    Stationary a A G W R (p+w) (turn A w p) (localWidth A w p) := by
  obtain ⟨hA,_,hW,hR,ha⟩ := c.scale_pos
  obtain ⟨hp1,hrlo,hrhi⟩ := mem_filter.mp hp
  let r := (p:ℝ)+w
  let t := turn A w p
  let V := localWidth A w p
  have hp0 : (1:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp1).1
  have hr1 : 1 ≤ r := hp0.trans (le_add_of_nonneg_right c.hw)
  have hr : 0 < r := by linarith
  have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hA hr)
  have hv : 0 < V := Real.sqrt_pos.mpr (div_pos ht hr)
  have he : A = r*t^2 := by
    change A = r*(Real.sqrt (A/r))^2
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hr.ne']
  have he' : t = r*V^2 := by
    change t = r*(Real.sqrt (t/r))^2
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hr.ne']
  change R/8 ≤ r at hrlo
  change r ≤ 2*R at hrhi
  have hl : (a:ℝ)/2 ≤ t := by
    apply le_of_sq_le_sq _ ht.le
    apply le_of_mul_le_mul_left _ hr
    linarith only [mul_le_mul_of_nonneg_right hrhi (sq_nonneg (a:ℝ)),he,c.hval,hA]
  have hh : t ≤ 4*(a:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_left _ hr
    linarith only [mul_le_mul_of_nonneg_right hrlo (sq_nonneg (a:ℝ)),he,c.hval,hA]
  have hlv : W/4 ≤ V := by
    apply le_of_sq_le_sq _ hv.le
    apply le_of_mul_le_mul_left _ hr
    linarith only [mul_le_mul_of_nonneg_right hrhi (sq_nonneg W),c.hwid,he',hl,ha]
  have hhv : V ≤ 8*W := by
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_left _ hr
    linarith only [mul_le_mul_of_nonneg_right hrlo (sq_nonneg W),c.hwid,he',hh,ha]
  exact ⟨ha,c.hr,c.hg,c.hgw,hr1,he,he',hl,hh,hlv,hhv,c.hwid⟩

theorem slope_bounds {m : ℕ} (hm : m ∈ Icc a b) :
    R/4 ≤ A/(m:ℝ)^2 ∧ A/(m:ℝ)^2 ≤ R := by
  obtain ⟨_,_,_,hR,ha⟩ := c.scale_pos
  obtain ⟨ham,hmb⟩ := mem_Icc.mp hm
  have hma : (a:ℝ) ≤ m := by exact_mod_cast ham
  have hm0 := ha.trans_le hma
  have hmb' : (m:ℝ) ≤ 2*a := by exact_mod_cast (hmb.trans c.hhi)
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity),c.hval]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0.le hmb' 2) hR.le]
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hma 2) hR.le

theorem slope_iff {m p : ℕ} (hm : m ∈ Icc a b) :
    slopeIndex A w m = p ↔
    (p:ℝ)+w-1/2 ≤ A/(m:ℝ)^2 ∧ A/(m:ℝ)^2 < (p:ℝ)+w+1/2 := by
  obtain ⟨h1,_⟩ := c.slope_bounds hm
  have hp : 0 ≤ A/(m:ℝ)^2-w+1/2 := by linarith [c.hr,c.hw']
  unfold slopeIndex
  rw [Nat.floor_eq_iff hp]
  constructor <;> intro h <;> constructor <;> linarith

theorem slope_mem {m : ℕ} (hm : m ∈ Icc a b) :
    slopeIndex A w m ∈ harmonics R w := by
  let p := slopeIndex A w m
  have hp := (c.slope_iff (p:=p) hm).mp rfl
  obtain ⟨h1,h2⟩ := c.slope_bounds hm
  have hr := c.hr
  have hw := c.hw
  have hw' := c.hw'
  have hp1 : (1:ℝ) ≤ p := by linarith
  have hp2 : (p:ℝ) ≤ 2*R := by linarith
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by exact_mod_cast hp1,Nat.le_floor hp2⟩,
    by linarith,by linarith⟩

end ReciprocalChart

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- StationGate -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


def gate (G W : ℝ) : ℝ := G/(8192*W)

namespace Stationary
variable {a : ℕ} {A G W R r t V : ℝ} (s : Stationary a A G W R r t V)
include s

theorem scale_pos : 0 < G ∧ 0 < W ∧ 0 < V ∧ 0 < t ∧ 0 < r := by
  have hg : 0 < G := by linarith [s.hG]
  have hw : 0 < W := hg.trans_le s.hGW
  exact ⟨hg,hw,by linarith [s.hv0],by linarith [s.ha,s.ht0],by linarith [s.hr]⟩

theorem scale_bounds :
    G ≤ 4*V ∧ reach G V ≤ t ∧ gate G W ≤ 1/2 ∧ 0 < gate G W := by
  obtain ⟨hg,hw,hv,ht,hr⟩ := s.scale_pos
  have h : G ≤ 4*V := by linarith [s.hv0,s.hGW]
  refine ⟨h,?_,?_,by unfold gate;positivity⟩
  · unfold reach
    linarith only [mul_le_mul_of_nonneg_right h hv.le,s.hVt,
      le_mul_of_one_le_left (sq_nonneg V) s.hr,ht]
  · unfold gate
    rw [div_le_iff₀ (by positivity)]
    linarith only [s.hGW,hw]

theorem slope_formula {x : ℝ} (hx : (a:ℝ) ≤ x) :
    A/x^2-r = (t-x)/V^2*(t*(t+x)/x^2) := by
  obtain ⟨_,_,hv,ht,hr⟩ := s.scale_pos
  have hx0 := s.ha.trans_le hx
  rw [s.hrt,s.hVt]
  field_simp
  ring

theorem slope_ratio {x : ℝ} (hx : (a:ℝ) ≤ x) (hx' : x ≤ 2*a) :
    1/4 ≤ t*(t+x)/x^2 ∧ t*(t+x)/x^2 ≤ 20 := by
  have hx0 := s.ha.trans_le hx
  have ht := s.scale_pos.2.2.2.1
  have hl : x/4 ≤ t := by linarith only [hx',s.ht0]
  have hh : t ≤ 4*x := by linarith only [hx,s.ht1]
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hl hx0.le,sq_nonneg t]
  · linarith only [mul_le_mul hh (add_le_add hh (le_refl x)) (by positivity) (by positivity)]

theorem slope_center {x : ℝ} (hx : (a:ℝ) ≤ x) (hx' : x ≤ 2*a)
    (hc : |x-t| ≤ reach G V) : |A/x^2-r| < 1/2 := by
  obtain ⟨hg,hw,hv,_,_⟩ := s.scale_pos
  obtain ⟨hl,hh⟩ := s.slope_ratio hx hx'
  rw [s.slope_formula hx,abs_mul,abs_div,abs_sub_comm,abs_of_pos (sq_pos_of_pos hv),
    abs_of_nonneg (by linarith : 0 ≤ t*(t+x)/x^2)]
  refine lt_of_le_of_lt (mul_le_mul
    (div_le_div_of_nonneg_right hc (sq_nonneg _)) hh (by linarith) (by unfold reach;positivity)) ?_
  unfold reach
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right s.scale_bounds.1 hv.le,sq_pos_of_pos hv]

theorem slope_away {x : ℝ} (hx : (a:ℝ) ≤ x) (hx' : x ≤ 2*a)
    (hc : reach G V ≤ |x-t|) : gate G W ≤ |A/x^2-r| := by
  obtain ⟨hg,hw,hv,_,_⟩ := s.scale_pos
  obtain ⟨hl,_⟩ := s.slope_ratio hx hx'
  rw [s.slope_formula hx,abs_mul,abs_div,abs_sub_comm,abs_of_pos (sq_pos_of_pos hv),
    abs_of_nonneg (by linarith : 0 ≤ t*(t+x)/x^2)]
  refine le_trans ?_ (mul_le_mul (div_le_div_of_nonneg_right hc (sq_nonneg _)) hl
    (by norm_num) (by positivity))
  unfold reach gate
  calc
    _ ≤ G/(1024*V) := div_le_div_of_nonneg_left hg.le (by positivity) (by linarith [s.hv1])
    _ = _ := by field_simp;norm_num

theorem slopes_left {x : ℝ} (hx : (a:ℝ) ≤ x) (hx' : x ≤ 2*a)
    (hl : x < t-reach G V) : r+gate G W ≤ A/x^2 := by
  obtain ⟨hg,_,hv,_,_⟩ := s.scale_pos
  have hl0 : 0 ≤ reach G V := by unfold reach;positivity
  have h := s.slope_away hx hx' (by linarith [neg_le_abs (x-t)])
  have h1 : 0 ≤ A/x^2-r := by
    rw [s.slope_formula hx]
    exact mul_nonneg (div_nonneg (by linarith) (sq_nonneg _))
      ((by norm_num : (0:ℝ) ≤ 1/4).trans (s.slope_ratio hx hx').1)
  rw [abs_of_nonneg h1] at h
  linarith only [h]

theorem slopes_right {x : ℝ} (hx : (a:ℝ) ≤ x) (hx' : x ≤ 2*a)
    (hl : t+reach G V ≤ x) : A/x^2 ≤ r-gate G W := by
  obtain ⟨hg,_,hv,_,_⟩ := s.scale_pos
  have hl0 : 0 ≤ reach G V := by unfold reach;positivity
  have h := s.slope_away hx hx' (by linarith [le_abs_self (x-t)])
  have h1 : A/x^2-r ≤ 0 := by
    rw [s.slope_formula hx]
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
      ((by norm_num : (0:ℝ) ≤ 1/4).trans (s.slope_ratio hx hx').1)
  rw [abs_of_nonpos h1] at h
  linarith only [h]

end Stationary

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- SlopeTails -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


def action (A w : ℝ) (m : ℕ) := e (A/m+w*m)
def derivAction (A w x : ℝ) := w-A/x^2

theorem derivAction_mono {A w x y : ℝ} (hA : 0 < A) (hx : 0 < x) (hxy : x ≤ y) :
    derivAction A w x ≤ derivAction A w y :=
  sub_le_sub_left (div_le_div_of_nonneg_left hA.le (sq_pos_of_pos hx)
    (pow_le_pow_left₀ hx.le hxy 2)) _

def intervalHull (S : Finset ℕ) : Prop :=
  ∀ i j k : ℕ, i ∈ S → k ∈ S → i ≤ j → j ≤ k → j ∈ S

theorem slope_sum {S : Finset ℕ} {A w δ : ℝ} {d : ℤ} (hA : 0 < A)
    (hd : 0 < δ) (hd' : δ ≤ 1/2) (hS : intervalHull S)
    (h : ∀ m ∈ S, 1 ≤ m ∧ (d:ℝ)+δ ≤ derivAction A w m ∧ derivAction A w m ≤ (d:ℝ)+1-δ) :
    ‖∑ m ∈ S, action A w m‖ ≤ 2/δ := by
  by_cases hs : S.Nonempty
  · let l := S.min' hs
    let r := S.max' hs
    have hl : l ∈ S := min'_mem S hs
    have hr : r ∈ S := max'_mem S hs
    have hlr : l ≤ r := min'_le _ _ hr
    have he : S = Icc l r := by
      ext i
      exact ⟨fun hi => mem_Icc.mpr ⟨min'_le _ _ hi,le_max' _ _ hi⟩,
        fun hi => hS l i r hl hr (mem_Icc.mp hi).1 (mem_Icc.mp hi).2⟩
    have hl0 : (0:ℝ) < l := by exact_mod_cast (h l hl).1
    let f := fun x : ℝ => A/x+w*x
    have hder : ∀ x ∈ Set.Icc (l:ℝ) r, HasDerivAt f (derivAction A w x) x := by
      intro x hx
      have hx0 := hl0.trans_le hx.1
      have h1 := ((hasDerivAt_id x).inv hx0.ne').const_mul A
      have h2 := (hasDerivAt_id x).const_mul w
      have hh := h1.add h2
      have hval : A * (-1 / x^2)+w*1 = derivAction A w x := by unfold derivAction;ring
      simp only [id_eq,hval] at hh
      exact hh.congr_of_eventuallyEq (Eventually.of_forall fun y => by simp [f,div_eq_mul_inv])
    have hmono : MonotoneOn (derivAction A w) (Set.Icc (l:ℝ) r) :=
      fun _ hx _ _ hxy => derivAction_mono hA (hl0.trans_le hx.1) hxy
    have hb : ∀ x ∈ Set.Icc (l:ℝ) r, (d:ℝ)+δ ≤ derivAction A w x ∧
        derivAction A w x ≤ (d:ℝ)+1-δ := by
      intro x hx
      exact ⟨(h l hl).2.1.trans (derivAction_mono hA hl0 hx.1),
        (derivAction_mono hA (hl0.trans_le hx.1) hx.2).trans (h r hr).2.2⟩
    rw [he]
    have hz := vanDerCorput_first_deriv_mod_one (f:=f) (f':=derivAction A w) (m:=d) hlr hd hd' hder (Or.inl hmono) hb
    simpa only [action,e,f] using hz
  · rw [not_nonempty_iff_eq_empty.mp hs,sum_empty,norm_zero]
    positivity

def slopeCell (a b : ℕ) (A w : ℝ) (p : ℕ) :=
  (Icc a b).filter (fun m => slopeIndex A w m = p)

namespace ReciprocalChart
variable {a b : ℕ} {A w G W R : ℝ} (c : ReciprocalChart a b A w G W R)
include c

theorem cell_hull (p : ℕ) : intervalHull (slopeCell a b A w p) := by
  intro i j k hi hk hij hjk
  obtain ⟨hi,hpi⟩ := mem_filter.mp hi
  obtain ⟨hk,hpk⟩ := mem_filter.mp hk
  have hj := mem_Icc.mpr ⟨(mem_Icc.mp hi).1.trans hij,hjk.trans (mem_Icc.mp hk).2⟩
  have hi0 : (0:ℝ) < i := by exact_mod_cast c.hlo.trans (mem_Icc.mp hi).1
  have hj0 : (0:ℝ) < j := by exact_mod_cast c.hlo.trans (mem_Icc.mp hj).1
  have h1 := derivAction_mono (w:=w) c.scale_pos.1 hi0 (Nat.cast_le.mpr hij)
  have h2 := derivAction_mono (w:=w) c.scale_pos.1 hj0 (Nat.cast_le.mpr hjk)
  unfold derivAction at h1 h2
  rw [c.slope_iff hi] at hpi
  rw [c.slope_iff hk] at hpk
  exact mem_filter.mpr ⟨hj,(c.slope_iff hj).mpr ⟨by linarith,by linarith⟩⟩

theorem sides {p : ℕ} (hp : p ∈ harmonics R w) :
    let t := turn A w p
    let L := reach G (localWidth A w p)
    let S := slopeCell a b A w p
    ‖∑ m ∈ S.filter (fun m:ℕ => (m:ℝ) < t-L), action A w m‖ ≤ 2/gate G W ∧
    ‖∑ m ∈ S.filter (fun m:ℕ => t+L ≤ (m:ℝ)), action A w m‖ ≤ 2/gate G W := by
  let t := turn A w p
  let L := reach G (localWidth A w p)
  let S := slopeCell a b A w p
  have s := c.station hp
  obtain ⟨_,_,hg,hg0⟩ := s.scale_bounds
  have haux (m : ℕ) (hm : m ∈ S) :
      1 ≤ m ∧ (a:ℝ) ≤ m ∧ (m:ℝ) ≤ 2*a ∧
      (p:ℝ)+w-1/2 ≤ A/(m:ℝ)^2 ∧ A/(m:ℝ)^2 < (p:ℝ)+w+1/2 := by
    obtain ⟨hi,hp'⟩ := mem_filter.mp hm
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    exact ⟨c.hlo.trans h1,by exact_mod_cast h1,by exact_mod_cast h2.trans c.hhi,
      (c.slope_iff hi).mp hp'⟩
  constructor
  · refine slope_sum (A:=A) (w:=w) (d:=-(p:ℤ)-1) c.scale_pos.1 hg0 hg ?_ ?_
    · intro i j k hi hk hij hjk
      obtain ⟨h1,_⟩ := mem_filter.mp hi
      obtain ⟨h2,h3⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨c.cell_hull p _ _ _ h1 h2 hij hjk,
        (Nat.cast_le.mpr hjk).trans_lt h3⟩
    · intro m hm
      obtain ⟨h1,h2⟩ := mem_filter.mp hm
      obtain ⟨h3,h4,h5,h6,h7⟩ := haux m h1
      have h8 := s.slopes_left h4 h5 h2
      refine ⟨h3,?_⟩
      unfold derivAction;push_cast
      constructor <;> linarith
  · refine slope_sum (A:=A) (w:=w) (d:=-(p:ℤ)) c.scale_pos.1 hg0 hg ?_ ?_
    · intro i j k hi hk hij hjk
      obtain ⟨h1,h3⟩ := mem_filter.mp hi
      obtain ⟨h2,_⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨c.cell_hull p _ _ _ h1 h2 hij hjk,h3.trans (Nat.cast_le.mpr hij)⟩
    · intro m hm
      obtain ⟨h1,h2⟩ := mem_filter.mp hm
      obtain ⟨h3,h4,h5,h6,h7⟩ := haux m h1
      have h8 := s.slopes_right h4 h5 h2
      refine ⟨h3,?_⟩
      unfold derivAction;push_cast
      constructor <;> linarith

end ReciprocalChart

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- StationWave -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


theorem e_integer (n : ℕ) : e (n:ℝ) = 1 := by
  have h (k : ℤ) : e (k:ℝ) = 1 := by
    simp only [e,Complex.ofReal_intCast]
    rw [show 2 * (Real.pi:ℂ) * (k:ℂ) * Complex.I = (k:ℂ) * (2*Real.pi*Complex.I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I k
  simpa using h n

def stationaryWave (A r G V : ℝ) : ℂ := e (2*Real.sqrt (A*r))*((V:ℂ)*fresnel G)

theorem wave_trivial {A r G V : ℝ} (hg : 0 < G) (hv : 0 < V) :
    ‖stationaryWave A r G V‖ ≤ G*V := by
  have h : ‖fresnel G‖ ≤ 1*|G/256-(-(G/256))| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun _ _ => (norm_e _).le)
  rw [abs_of_nonneg (by linarith : 0 ≤ G/256-(-(G/256)))] at h
  unfold stationaryWave
  rw [norm_mul,norm_e,one_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hv,mul_comm V]
  exact mul_le_mul_of_nonneg_right (by linarith) hv.le

namespace Stationary
variable {a p : ℕ} {A G W R w t V : ℝ} (s : Stationary a A G W R (p+w) t V)
include s

theorem phase_shift {m : ℕ} (hm : (a:ℝ) ≤ m) :
    action A w m =
      e (2*Real.sqrt (A*(p+w))) * chirp t V m *
        e (-(((m:ℝ)-t)^3) / (m*V^2)) := by
  obtain ⟨_,_,hv,ht,hr⟩ := s.scale_pos
  have hm0 := s.ha.trans_le hm
  have hr' : Real.sqrt (A*(p+w)) = ((p:ℝ)+w)*t := by
    rw [s.hrt,show ((p:ℝ)+w)*t^2*(p+w) = (((p:ℝ)+w)*t)^2 by ring,Real.sqrt_sq (by positivity)]
  have he : action A w m = e (A/m+((p:ℝ)+w)*m) := by
    rw [show A/m+((p:ℝ)+w)*m = (A/m+w*m)+((p*m:ℕ):ℝ) by push_cast;ring,
      e_add,e_integer,mul_one]
    rfl
  rw [he,hr',chirp,← e_add,← e_add]
  congr 1
  rw [s.hrt,s.hVt]
  field_simp
  ring

theorem local_remainder {m : ℕ} (hm : (a:ℝ) ≤ m) (hm' : m ∈ coreCells G V t) :
    ‖action A w m-e (2*Real.sqrt (A*(p+w))) * chirp t V m‖ ≤ 8*G^3*V/a := by
  obtain ⟨hg,_,hv,ht,hr⟩ := s.scale_pos
  have ha := s.ha
  have hm0 := ha.trans_le hm
  obtain ⟨h1,h2⟩ := mem_coreCells.mp hm'
  have hl : |(m:ℝ)-t| ≤ G*V := by
    unfold reach at h1 h2
    rw [abs_le]
    constructor <;> linarith only [h1,h2,mul_pos hg hv]
  rw [s.phase_shift hm,← mul_sub_one,norm_mul,norm_mul,norm_e,
    show ‖chirp t V m‖ = 1 from norm_e _,one_mul,one_mul]
  refine (phase_eight _).trans ?_
  rw [abs_div,abs_neg,abs_pow,abs_of_pos (by positivity : 0 < (m:ℝ)*V^2)]
  calc
    _ ≤ 8*((G*V)^3/(a*V^2)) := mul_le_mul_of_nonneg_left
      (div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) hl 3)
        (by positivity) (mul_le_mul_of_nonneg_right hm (sq_nonneg V))) (by norm_num)
    _ = _ := by field_simp

theorem stationary_full (hf : ∀ m ∈ coreCells G V t, (a:ℝ) ≤ m) :
    ‖(∑ m ∈ coreCells G V t, action A w m) - stationaryWave A (p+w) G V‖ ≤
      3072*G^4/R + 2400*G^3/W + 1 := by
  obtain ⟨hg,hw,hv,_,_⟩ := s.scale_pos
  obtain ⟨hgv,hvt,_,_⟩ := s.scale_bounds
  have ha := s.ha
  have hr : 0 < R := by linarith [s.hR]
  let z := e (2*Real.sqrt (A*(p+w)))
  let S := coreCells G V t
  have h1 : ‖(∑ m ∈ S, action A w m) - z*(∑ m ∈ S, chirp t V m)‖ ≤ 3072*G^4/R := by
    rw [mul_sum,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _m ∈ S, 8*G^3*V/a := sum_le_sum fun _ h => s.local_remainder (hf _ h) h
      _ = (S.card:ℝ)*(8*G^3*V/a) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ 6*G*V*(8*G^3*V/a) :=
        mul_le_mul_of_nonneg_right (coreCells_card s.hG hv hgv hvt) (by positivity)
      _ ≤ 6*G*(8*W)*(8*G^3*(8*W)/a) := by gcongr <;> exact s.hv1
      _ = _ := by rw [s.hwid];field_simp;ring
  have h2 : ‖z*(∑ m ∈ S, chirp t V m)-stationaryWave A (p+w) G V‖ ≤
      2400*G^3/W+1 := by
    unfold stationaryWave z S
    rw [← mul_sub,norm_mul,norm_e,one_mul]
    refine (chirp_sum s.hG hv hgv hvt).trans (add_le_add ?_ le_rfl)
    rw [div_le_div_iff₀ hv hw]
    linarith only [mul_le_mul_of_nonneg_left s.hv0 (show 0 ≤ G^3 by positivity)]
  rw [← dist_eq_norm]
  rw [← dist_eq_norm] at h1 h2
  exact (dist_triangle _ _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

end Stationary

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- Crossing -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


def centerCell (a b : ℕ) (A w G : ℝ) (p : ℕ) :=
  coreCells G (localWidth A w p) (turn A w p) ∩ Icc a b

def rootTerm (a b : ℕ) (A w G : ℝ) (p : ℕ) : ℂ :=
  if (a:ℝ) ≤ turn A w p ∧ turn A w p ≤ b
  then stationaryWave A (p+w) G (localWidth A w p) else 0

def toll (p j : ℕ) (G W : ℝ) := if p=j then 56*G*W else 0

def rootCost (G W R : ℝ) := 3072*G^4/R + 2400*G^3/W + 1

namespace ReciprocalChart
variable {a b : ℕ} {A w G W R : ℝ} (c : ReciprocalChart a b A w G W R)
include c

theorem cell_center {p m : ℕ} (hp : p ∈ harmonics R w) (hm : m ∈ centerCell a b A w G p) :
    slopeIndex A w m = p := by
  obtain ⟨hc,hi⟩ := mem_inter.mp hm
  obtain ⟨h1,h2⟩ := mem_coreCells.mp hc
  obtain ⟨ha,hb⟩ := mem_Icc.mp hi
  have hlo : (a:ℝ) ≤ m := by exact_mod_cast ha
  have hhi : (m:ℝ) ≤ 2*a := by exact_mod_cast hb.trans c.hhi
  have hs := (c.station hp).slope_center hlo hhi (abs_le.mpr ⟨by linarith,by linarith⟩)
  rw [abs_lt] at hs
  rw [c.slope_iff hi]
  constructor <;> linarith

theorem cell_offcenter {p : ℕ} (hp : p ∈ harmonics R w) :
    ‖(∑ m ∈ slopeCell a b A w p, action A w m) -
      (∑ m ∈ centerCell a b A w G p, action A w m)‖ ≤ 32768*W/G := by
  let S := slopeCell a b A w p
  let t := turn A w p
  let L := reach G (localWidth A w p)
  let Z := centerCell a b A w G p
  let U := S.filter (fun m:ℕ => (m:ℝ) < t-L)
  let V := S.filter (fun m:ℕ => t+L ≤ (m:ℝ))
  obtain ⟨hg,hw,hv,_,_⟩ := (c.station hp).scale_pos
  have hl : 0 ≤ L := by unfold L reach; positivity
  have he : S = U ∪ V ∪ Z := by
    ext m
    simp only [U,V,Z,centerCell,mem_union,mem_filter,mem_inter,mem_coreCells]
    change m ∈ S ↔ ((m ∈ S ∧ (m:ℝ)<t-L) ∨ (m ∈ S ∧ t+L ≤ (m:ℝ))) ∨
      ((t-L ≤ m ∧ (m:ℝ)<t+L) ∧ m ∈ Icc a b)
    constructor
    · intro hm
      by_cases h : (m:ℝ)<t-L
      · exact Or.inl (Or.inl ⟨hm,h⟩)
      by_cases h' : t+L ≤ (m:ℝ)
      · exact Or.inl (Or.inr ⟨hm,h'⟩)
      exact Or.inr ⟨⟨le_of_not_gt h,lt_of_not_ge h'⟩,(mem_filter.mp hm).1⟩
    · rintro ((⟨h,_⟩|⟨h,_⟩)|⟨h,hi⟩)
      · exact h
      · exact h
      · exact mem_filter.mpr ⟨hi,c.cell_center hp (mem_inter.mpr ⟨mem_coreCells.mpr h,hi⟩)⟩
  have hUV : Disjoint U V := by
    rw [disjoint_left]
    intro m hm hn
    linarith only [(mem_filter.mp hm).2,(mem_filter.mp hn).2,hl]
  have hZ : Disjoint (U ∪ V) Z := by
    rw [disjoint_left]
    intro m hm hn
    obtain ⟨h1,h2⟩ := mem_coreCells.mp (mem_inter.mp hn).1
    rcases mem_union.mp hm with h|h
    · exact (mem_filter.mp h).2.not_ge h1
    · exact h2.not_ge (mem_filter.mp h).2
  change ‖(∑ m ∈ S, action A w m)-(∑ m ∈ Z, action A w m)‖ ≤ _
  rw [he,sum_union hZ,sum_union hUV,add_sub_cancel_right]
  obtain ⟨h1,h2⟩ := c.sides hp
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  unfold gate
  field_simp;ring

theorem core_unclipped {p : ℕ} (hp : p ∈ harmonics R w)
    (ha : p ≠ slopeIndex A w a) (hb : p ≠ slopeIndex A w b) :
    let t := turn A w p
    let S := coreCells G (localWidth A w p) t
    centerCell a b A w G p = if (a:ℝ) ≤ t ∧ t ≤ b then S else ∅ := by
  let t := turn A w p
  let L := reach G (localWidth A w p)
  let S := coreCells G (localWidth A w p) t
  have h1 : a ∉ S := fun h => ha (c.cell_center hp (mem_inter.mpr
    ⟨h,mem_Icc.mpr ⟨le_rfl,c.hmid⟩⟩)).symm
  have h2 : b ∉ S := fun h => hb (c.cell_center hp (mem_inter.mpr
    ⟨h,mem_Icc.mpr ⟨c.hmid,le_rfl⟩⟩)).symm
  have hna : ¬ (t-L ≤ a ∧ (a:ℝ) < t+L) := fun h => h1 (mem_coreCells.mpr h)
  have hnb : ¬ (t-L ≤ b ∧ (b:ℝ) < t+L) := fun h => h2 (mem_coreCells.mpr h)
  obtain ⟨hg,_,hv,_,_⟩ := (c.station hp).scale_pos
  have hl : 0 < L := by unfold L reach;positivity
  change S ∩ Icc a b = if (a:ℝ) ≤ t ∧ t ≤ b then S else ∅
  split
  next h =>
    ext m
    rw [mem_inter]
    refine ⟨fun hx => hx.1,fun hx => ⟨hx,mem_Icc.mpr ⟨?_,?_⟩⟩⟩
    · have hm : t-L ≤ m := (mem_coreCells.mp hx).1
      by_contra! hn
      have h' : (m:ℝ)<a := by exact_mod_cast hn
      exact hna ⟨hm.trans h'.le,by linarith⟩
    · have hm : (m:ℝ)<t+L := (mem_coreCells.mp hx).2
      by_contra! hn
      have h' : (b:ℝ)< m := by exact_mod_cast hn
      exact hnb ⟨by linarith,h'.trans hm⟩
  next h =>
    rw [eq_empty_iff_forall_notMem]
    intro m hm
    obtain ⟨hS,hI⟩ := mem_inter.mp hm
    have hm1 : t-L ≤ m := (mem_coreCells.mp hS).1
    have hm2 : (m:ℝ)<t+L := (mem_coreCells.mp hS).2
    have hm3 : (a:ℝ) ≤ m := by exact_mod_cast (mem_Icc.mp hI).1
    have hm4 : (m:ℝ) ≤ b := by exact_mod_cast (mem_Icc.mp hI).2
    refine h ⟨?_,?_⟩
    · by_contra! h'
      exact hna ⟨by linarith,lt_of_le_of_lt hm3 hm2⟩
    · by_contra! h'
      exact hnb ⟨hm1.trans hm4,by linarith⟩

end ReciprocalChart
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- BTransform -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


def dualAction (a b : ℕ) (A w G R : ℝ) : ℂ :=
  ∑ p ∈ harmonics R w, rootTerm a b A w G p

namespace ReciprocalChart
variable {a b : ℕ} {A w G W R : ℝ} (c : ReciprocalChart a b A w G W R)
include c

theorem central_estimate {p : ℕ} (hp : p ∈ harmonics R w) :
    ‖(∑ m ∈ centerCell a b A w G p, action A w m)-rootTerm a b A w G p‖ ≤
      rootCost G W R + toll p (slopeIndex A w a) G W + toll p (slopeIndex A w b) G W := by
  let V := localWidth A w p
  let t := turn A w p
  let T := centerCell a b A w G p
  have s := c.station hp
  obtain ⟨hg,hw,hv,_,_⟩ := s.scale_pos
  obtain ⟨hgv,hvt,_,_⟩ := s.scale_bounds
  have hr := c.scale_pos.2.2.2.1
  have he : 0 ≤ rootCost G W R := by unfold rootCost; positivity
  have htriv : ‖(∑ m ∈ T, action A w m)-rootTerm a b A w G p‖ ≤ 56*G*W := by
    have h1 : ‖∑ m ∈ T, action A w m‖ ≤ 6*G*V := by
      refine (norm_sum_le _ _).trans ?_
      simp only [action,norm_e,sum_const,nsmul_eq_mul,mul_one]
      exact (Nat.cast_le.mpr (card_le_card (show T ⊆ coreCells G V t from inter_subset_left))).trans
        (coreCells_card s.hG hv hgv hvt)
    have h2 : ‖rootTerm a b A w G p‖ ≤ G*V := by
      unfold rootTerm
      split
      · exact wave_trivial hg hv
      · rw [norm_zero];exact mul_nonneg hg.le hv.le
    refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans ?_)
    unfold V
    linarith only [mul_le_mul_of_nonneg_left s.hv1 hg.le]
  by_cases ha : p = slopeIndex A w a
  · have ha' : 0 ≤ toll p (slopeIndex A w b) G W := by unfold toll;split <;> positivity
    rw [show toll p (slopeIndex A w a) G W = 56*G*W by simp [toll,ha]]
    exact htriv.trans (by linarith only [he,ha'])
  by_cases hb : p = slopeIndex A w b
  · have ha' : 0 ≤ toll p (slopeIndex A w a) G W := by unfold toll;split <;> positivity
    rw [show toll p (slopeIndex A w b) G W = 56*G*W by simp [toll,hb]]
    exact htriv.trans (by linarith only [he,ha'])
  have h := c.core_unclipped hp ha hb
  dsimp only at h
  rw [h,rootTerm,toll,toll,ite_eq_right ha,ite_eq_right hb,add_zero,add_zero]
  split
  next h' =>
    rw [ite_eq_left h'] at h
    apply s.stationary_full
    intro m hm
    rw [← h] at hm
    exact_mod_cast (mem_Icc.mp (mem_inter.mp hm).2).1
  next => simpa using he

theorem cell_estimate {p : ℕ} (hp : p ∈ harmonics R w) :
    ‖(∑ m ∈ slopeCell a b A w p, action A w m)-rootTerm a b A w G p‖ ≤
      (32768*W/G+rootCost G W R)+toll p (slopeIndex A w a) G W+toll p (slopeIndex A w b) G W := by
  have h1 := c.cell_offcenter hp
  have h2 := c.central_estimate hp
  rw [← dist_eq_norm] at h1 h2 ⊢
  exact (dist_triangle _ _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

theorem B_transform :
    ‖(∑ m ∈ Icc a b, action A w m)-dualAction a b A w G R‖ ≤
      2*R*(32768*W/G+rootCost G W R)+112*G*W := by
  obtain ⟨_,hg,hw,hr,_⟩ := c.scale_pos
  let S := harmonics R w
  let E := 32768*W/G+rootCost G W R
  have hE : 0 ≤ E := by unfold E rootCost;positivity
  have h1 : (∑ p ∈ S, ∑ m ∈ slopeCell a b A w p, action A w m) =
      ∑ m ∈ Icc a b, action A w m :=
    sum_fiberwise_of_maps_to (fun _ h => c.slope_mem h) (action A w)
  have ht (j : ℕ) : (∑ p ∈ S, toll p j G W) ≤ 56*G*W := by
    unfold toll
    rw [sum_ite_eq']
    split
    · exact le_rfl
    · positivity
  unfold dualAction
  rw [← h1,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ S, (E+toll p (slopeIndex A w a) G W+toll p (slopeIndex A w b) G W) :=
      sum_le_sum fun _ h => c.cell_estimate h
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
      have hc : (S.card:ℝ) * E ≤ 2*R*E := mul_le_mul_of_nonneg_right c.harmonics_card hE
      change (S.card:ℝ)*E + _ + _ ≤ 2*R*E + _
      linarith only [hc,ht (slopeIndex A w a),ht (slopeIndex A w b)]

theorem B_uniform {U : ℝ} (h1 : R*W/G ≤ U) (h2 : G^4 ≤ U) (h3 : R*G^3/W ≤ U)
    (h4 : G*W ≤ U) :
    ‖(∑ m ∈ Icc a b, action A w m)-dualAction a b A w G R‖ ≤ 80000*U := by
  obtain ⟨_,hg,hw,hr,_⟩ := c.scale_pos
  have hR : R ≤ U := ((le_div_iff₀ hg).mpr (mul_le_mul_of_nonneg_left c.hgw hr.le)).trans h1
  have hu := hr.trans_le hR
  refine c.B_transform.trans ?_
  unfold rootCost
  calc
    _ = 65536*(R*W/G) + 6144*G^4 + 4800*(R*G^3/W) + 2*R + 112*(G*W) := by field_simp;ring
    _ ≤ _ := by linarith only [h1,h2,h3,h4,hR,hu]

end ReciprocalChart
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- RootBudget -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


theorem root_budget {N a U G W R : ℝ} (hx : 0 < N) (ha : 0 < a)
    (hu : 0 < U) (hg : 0 < G) (hw : 0 < W) (hr : 0 < R)
    (hwid : a = R*W^2) (hg2 : G^2*U^3 = N)
    (hs : a^2 ≤ N) (hu2 : N^2 ≤ U^7) (h3 : N^3 ≤ a^2*U^7)
    (hlo : N ≤ a*U^2) (hR : R*(a*U) ≤ N) (hA : U^2 ≤ R*a) :
    G ≤ W ∧ R*W/G ≤ U ∧ G^4 ≤ U ∧ R*G^3/W ≤ U ∧ G*W ≤ U := by
  have hr1 : R ≤ N/(a*U) := (le_div_iff₀ (by positivity)).mpr hR
  have hg1 : G^2 = N/U^3 := (eq_div_iff (by positivity : U^3 ≠ 0)).mpr hg2
  have hratio : G/W ≤ N/(a*U^2) := by
    rw [div_le_div_iff₀ hw (by positivity)]
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_left _ hr
    calc
      _ = (G^2*U^3)*a*(R*(a*U)) := by ring
      _ ≤ N*a*N := mul_le_mul (by rw [hg2]) hR (by positivity) (by positivity)
      _ = _ := by rw [hwid];ring
  have hgw : G ≤ W := (div_le_one hw).mp
    (hratio.trans ((div_le_one (by positivity)).mpr hlo))
  refine ⟨hgw,?_,?_,?_,?_⟩
  · rw [div_le_iff₀ hg]
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_right _ hu
    calc
      _ = R*((R*W^2)*U) := by ring
      _ ≤ N := by rw [← hwid];exact hR
      _ = _ := by rw [← hg2];ring
  · apply le_of_mul_le_mul_right _ (show 0 < U^6 by positivity)
    calc
      _ = (G^2*U^3)^2 := by ring
      _ ≤ U^7 := by rw [hg2]; exact hu2
      _ = _ := by ring
  · calc
      _ = R*G^2*(G/W) := by ring
      _ ≤ (N/(a*U))*G^2*(N/(a*U^2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hr1 (sq_nonneg _))
          hratio (by positivity) (by positivity)
      _ = N^3/(a^2*U^6) := by rw [hg1];field_simp
      _ ≤ U := by rw [div_le_iff₀ (by positivity)];linarith only [h3]
  · apply le_of_sq_le_sq _ hu.le
    apply le_of_mul_le_mul_right _ (show 0 < U^5 by positivity)
    have hW : W^2*U^2 ≤ a^2 := by
      refine (mul_le_mul_of_nonneg_left hA (sq_nonneg W)).trans_eq ?_
      rw [hwid];ring
    calc
      _ = G^2*U^3*(W^2*U^2) := by ring
      _ ≤ N*N := mul_le_mul hg2.le (hW.trans hs) (by positivity) hx.le
      _ ≤ U^7 := by simpa only [sq] using hu2
      _ = _ := by ring

def stretch (N : ℕ) := Real.sqrt ((N:ℝ)/(U N)^3)

theorem power_budget {N a : ℕ} (hN : 2 ≤ N)
    (ha : (N:ℝ)^((167:ℝ)/416) < a) :
    1 ≤ stretch N ∧ (stretch N)^2*(U N)^3 = N ∧
    (N:ℝ)^2 ≤ (U N)^7 ∧ (N:ℝ)^3 ≤ (a:ℝ)^2*(U N)^7 ∧ (N:ℝ) ≤ a*(U N)^2 := by
  have hx : (0:ℝ) < N := by positivity
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hu : 0 < U N := by unfold U;positivity
  have h3 : (U N)^3 ≤ N := by
    unfold U
    rw [← Real.rpow_natCast _ 3,← Real.rpow_mul hx.le]
    conv_rhs => rw [← Real.rpow_one (N:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  refine ⟨Real.one_le_sqrt.mpr ((one_le_div (by positivity)).mpr h3),?_,?_,?_,?_⟩
  · unfold stretch
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]
  · unfold U
    rw [← Real.rpow_natCast _ 7,← Real.rpow_mul hx.le,← Real.rpow_natCast (N:ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) ha.le 2) (by positivity : 0 ≤ (U N)^7))
    unfold U
    rw [← Real.rpow_natCast _ 7,← Real.rpow_mul hx.le,
      ← Real.rpow_natCast _ 2,← Real.rpow_mul hx.le,← Real.rpow_add hx,
      ← Real.rpow_natCast (N:ℝ) 3]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right ha.le (sq_nonneg (U N)))
    unfold U
    rw [← Real.rpow_natCast _ 2,← Real.rpow_mul hx.le,← Real.rpow_add hx]
    conv_lhs => rw [← Real.rpow_one (N:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- RootSupport -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


def amper (s : Sector) (N n : ℕ) := (n:ℝ)*N/den s
def rate (s : Sector) (N n a : ℕ) := amper s N n/(a:ℝ)^2

def rootAction (s : Sector) (N a b n : ℕ) (w : ℝ) : ℂ :=
  if 16 ≤ rate s N n a then dualAction a b (amper s N n) w (stretch N) (rate s N n a) else 0

theorem raw_parameters (s : Sector) {N a b n : ℕ}
    (hN : 2 ≤ N) (_ha : 1 ≤ a) (hab : a ≤ b) (hcap : b ≤ N.sqrt)
    (hn : n ∈ live s N a (cut N a)) :
    2 ≤ a ∧ 0 < amper s N n ∧ (a:ℝ)^2 ≤ N ∧ (a:ℝ)^2 ≤ 4*amper s N n ∧
      (a:ℝ)*(U N)^2 < amper s N n ∧ amper s N n * U N ≤ a*(N:ℝ) ∧
      (N:ℝ)^((167:ℝ)/416) < a := by
  obtain ⟨⟨hn1,hnK⟩,h⟩ := mem_live.mp hn
  obtain ⟨_,hlarge⟩ := inside_forces_large s hN hnK h
  obtain ⟨hd1,hd4⟩ := den_bounds s
  have hd : 0 < den s := by linarith
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hx : (0:ℝ) < N := by positivity
  have hx1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hu : 0 < U N := by unfold U;positivity
  have hna : (n:ℝ)*U N ≤ a := (le_div_iff₀ hu).mp
    ((Nat.cast_le.mpr hnK).trans (Nat.floor_le (by positivity)))
  have hs : (a:ℝ)^2 ≤ N := by
    exact_mod_cast ((Nat.pow_le_pow_left (hab.trans hcap) 2).trans (Nat.sqrt_le' _))
  have ha1 : (1:ℝ)<a :=
    lt_of_le_of_lt (Real.one_le_rpow hx1 (by norm_num)) hlarge
  have hr : (N:ℝ)/4 ≤ amper s N n := div_le_div₀ (by positivity)
    (le_mul_of_one_le_left hx.le hn') hd hd4
  refine ⟨by exact_mod_cast ha1,by linarith only [hx,hr],hs,by linarith only [hr,hs],
    h.1,?_,hlarge⟩
  calc
    _ ≤ ((n:ℝ)*N)*U N :=
      mul_le_mul_of_nonneg_right (div_le_self (by positivity) hd1) hu.le
    _ = (n:ℝ)*U N*N := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hna hx.le

theorem one_root_action (s : Sector) {N a b n : ℕ} {w : ℝ}
    (hN : 2 ≤ N) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) (hcap : b ≤ N.sqrt)
    (hn : n ∈ live s N a (cut N a)) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    ‖(∑ m ∈ Icc a b, action (amper s N n) w m)-rootAction s N a b n w‖ ≤ 80000*U N := by
  obtain ⟨ha2,hA,hs,h4,hlo,hhi,hlarge⟩ := raw_parameters s hN ha hab hcap hn
  obtain ⟨hg,hg2,hu2,h3,hu3⟩ := power_budget hN hlarge
  have hx : (0:ℝ)<N := by positivity
  have ha0 : (0:ℝ)<a := by positivity
  have hu : 0 < U N := by unfold U;positivity
  have hg0 : 0 < stretch N := by linarith
  let A := amper s N n
  let R := rate s N n a
  have hr : 0 < R := div_pos hA (sq_pos_of_pos ha0)
  have hval : A = R*(a:ℝ)^2 := (div_mul_cancel₀ _ (sq_pos_of_pos ha0).ne').symm
  unfold rootAction
  split
  next hR =>
    let W := Real.sqrt ((a:ℝ)/R)
    have hW : 0 < W := Real.sqrt_pos.mpr (div_pos ha0 hr)
    have hwid : (a:ℝ) = R*W^2 := by
      unfold W
      rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hr.ne']
    have h1 : R*(a*U N) ≤ N := by
      apply le_of_mul_le_mul_left _ ha0
      calc
        _ = A*U N := by rw [hval];ring
        _ ≤ _ := hhi
    have h2 : (U N)^2 ≤ R*a := by
      apply le_of_mul_le_mul_left _ ha0
      exact hlo.le.trans_eq (hval.trans (by ring))
    obtain ⟨hgw,hb1,hb2,hb3,hb4⟩ := root_budget hx ha0 hu hg0 hW hr hwid hg2 hs hu2 h3 hu3 h1 h2
    have c : ReciprocalChart a b A w (stretch N) W R :=
      ⟨ha,hab,hb,hw,hw',hR,hg,hgw,hwid,hval⟩
    exact c.B_uniform hb1 hb2 hb3 hb4
  next hR =>
    rw [sub_zero]
    have hx1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hu1 : 1 ≤ U N := Real.one_le_rpow hx1 (by norm_num)
    have hu4 : (a:ℝ) ≤ (U N)^2 := by
      have h := Real.le_sqrt_of_sq_le hs
      rw [Real.sqrt_eq_rpow] at h
      unfold U
      rw [← Real.rpow_natCast _ 2,← Real.rpow_mul hx.le]
      exact h.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
    have ha4 : (a:ℝ) ≤ (4*U N)^2 := by linarith only [hu4,sq_nonneg (U N)]
    have h5 : A ≤ a*(4*U N)^2 := by
      have h0 : R < 16 := lt_of_not_ge hR
      calc
        _ ≤ 16*(a:ℝ)^2 := hval.le.trans (mul_le_mul_of_nonneg_right h0.le (sq_nonneg _))
        _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hu4 ha0.le]
    exact (vdc2_twisted_band w ha2 hab hb (by linarith) ha4 h4 h5).trans
      (by linarith only [hu])


/-- Support of nonzero terms. The compressed integer k=n(4p+j) is independent
    of the starting M-block. -/
theorem root_product_range (s : Sector) {N a b n p j : ℕ}
    (hN : 2 ≤ N) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) (hcap : b ≤ N.sqrt)
    (hn : n ∈ live s N a (cut N a))
    (hp : p ∈ harmonics (rate s N n a) (grid 4 j))
    (hz : rootTerm a b (amper s N n) (grid 4 j) (stretch N) p ≠ 0) :
    den s*(N:ℝ)^((27:ℝ)/104) < ((n*(4*p+j):ℕ):ℝ) ∧
      den s*((n*(4*p+j):ℕ):ℝ) ≤ 4*(N:ℝ)^((77:ℝ)/208) := by
  obtain ⟨_,hA,_,_,hlo,_,_⟩ := raw_parameters s hN ha hab hcap hn
  obtain ⟨⟨_,hnK⟩,_⟩ := mem_live.mp hn
  have hd : 0 < den s := lt_of_lt_of_le zero_lt_one (den_bounds s).1
  have hu : 0 < U N := by unfold U;positivity
  have hx : (0:ℝ)<N := by positivity
  have ha0 : (0:ℝ)<a := by positivity
  let A := amper s N n
  let r := (p:ℝ)+grid 4 j
  let t := turn A (grid 4 j) p
  let k := ((n*(4*p+j):ℕ):ℝ)
  have hra : 1 ≤ p := (mem_Icc.mp (mem_filter.mp hp).1).1
  have hr : 0 < r := by unfold r grid;positivity
  have hk : k = 4*(n:ℝ)*r := by unfold k r grid;push_cast;ring
  have hden : A*den s = n*N := div_mul_cancel₀ _ hd.ne'
  have ht : (a:ℝ) ≤ t ∧ t ≤ b := by
    by_contra h
    exact hz (ite_eq_right h)
  have he : A = r*t^2 := by
    change A = r*(Real.sqrt (A/r))^2
    rw [Real.sq_sqrt (div_pos hA hr).le,mul_div_cancel₀ _ hr.ne']
  have hr1 : r*(a:ℝ)^2 ≤ A := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ha0.le ht.1 2) hr.le).trans_eq he.symm
  have hr2 : A ≤ r*(2*(a:ℝ))^2 := he.le.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (ha0.le.trans ht.1) (ht.2.trans (by exact_mod_cast hb)) 2) hr.le)
  have hn1 : (n:ℝ)*U N ≤ a := (le_div_iff₀ hu).mp
    ((Nat.cast_le.mpr hnK).trans (Nat.floor_le (by positivity)))
  have he1 : (N:ℝ)^((27:ℝ)/104)*N = (U N)^4 := by
    unfold U
    rw [← Real.rpow_add_one hx.ne',← Real.rpow_natCast _ 4,← Real.rpow_mul hx.le]
    norm_num
  have he2 : (N:ℝ)^((77:ℝ)/208)*(U N)^2 = N := by
    unfold U
    rw [← Real.rpow_natCast _ 2,← Real.rpow_mul hx.le,← Real.rpow_add hx]
    norm_num
  change den s*(N:ℝ)^((27:ℝ)/104) < k ∧ den s*k ≤ _
  constructor
  · apply lt_of_mul_lt_mul_right _ hx.le
    rw [mul_assoc,he1,hk,show 4*(n:ℝ)*r*N = den s*(4*r*A) by
      linarith only [congrArg (fun x:ℝ => 4*r*x) hden]]
    apply mul_lt_mul_of_pos_left _ hd
    apply lt_of_mul_lt_mul_left _ (sq_nonneg (a:ℝ))
    calc
      _ = ((a:ℝ)*(U N)^2)^2 := by ring
      _ < A^2 := pow_lt_pow_left₀ hlo (by positivity) (by decide)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hr2 hA.le]
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos hu)
    rw [mul_assoc 4,he2,hk]
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha0)
    calc
      _ = 4*(den s)*(r*(a:ℝ)^2)*((n:ℝ)*(U N)^2) := by ring
      _ ≤ 4*den s*A*((n:ℝ)*(U N)^2) := by gcongr
      _ = 4*(N:ℝ)*((n:ℝ)*U N)^2 := by
        linarith only [congrArg (fun x:ℝ => 4*n*(U N)^2*x) hden]
      _ ≤ _ := by
        rw [mul_comm ((a:ℝ)^2)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn1 2) (by positivity)

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- RootResidue -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


def residueRoot (s : Sector) (N a b n r : ℕ) : ℂ :=
  (∑ j ∈ range 4, rootAction s N a b n (grid 4 j)*star (ph 4 r j))/4

def rootFreq (s : Sector) (N a b n : ℕ) : ℂ :=
  e (n*shift s) * (if s=1 then residueRoot s N a b n 1 else
    if s=3 then residueRoot s N a b n 3 else rootAction s N a b n 0)

theorem fourier_residue (S : Finset ℕ) (f : ℕ → ℂ) {r : ℕ} (hr : r < 4) :
    (4:ℂ) * (∑ m ∈ S with m % 4 = r, f m) =
      ∑ j ∈ range 4, (∑ m ∈ S, f m * ph 4 m j) * star (ph 4 r j) := by
  have hfour (m : ℕ) : (∑ j ∈ range 4, ph 4 m j * star (ph 4 r j)) =
      if m % 4=r then (4:ℂ) else 0 := by
    simp_rw [ph4 m]
    simpa using ph_pair 4 (m % 4) r (Nat.mod_lt m (by norm_num)) hr
  rw [sum_filter,mul_sum]
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  simp_rw [mul_assoc]
  rw [← mul_sum,hfour]
  split_ifs <;> ring

theorem residue_error (s : Sector) {N a b n r : ℕ}
    (hN : 2 ≤ N) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) (hcap : b ≤ N.sqrt)
    (hn : n ∈ live s N a (cut N a)) (hr : r < 4) :
    ‖(∑ m ∈ Icc a b with m % 4=r, action (amper s N n) 0 m)-residueRoot s N a b n r‖ ≤
      80000*U N := by
  let A := amper s N n
  let f := action A 0
  let T := ∑ m ∈ Icc a b with m % 4=r, f m
  let D := residueRoot s N a b n r
  have he : (4:ℂ)*(T-D) =
      ∑ j ∈ range 4, ((∑ m ∈ Icc a b, action A (grid 4 j) m) -
        rootAction s N a b n (grid 4 j))*star (ph 4 r j) := by
    rw [mul_sub]
    have hT := fourier_residue (Icc a b) f hr
    have hD : 4*D = ∑ j ∈ range 4, rootAction s N a b n (grid 4 j)*star (ph 4 r j) :=
      mul_div_cancel₀ _ (by norm_num)
    unfold T
    rw [hT,hD,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [sub_mul]
    have hm (m : ℕ) : f m * ph 4 m j = action A (grid 4 j) m := by
      unfold f ph action
      rw [← e_add]
      congr 1;ring
    simp_rw [hm]
  have hh : ‖(4:ℂ)*(T-D)‖ ≤ 4*(80000*U N) := by
    rw [he]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ range 4, 80000*U N := by
        refine sum_le_sum fun j hj => ?_
        have hw : 0 ≤ grid 4 j := by unfold grid;positivity
        have hw' : grid 4 j ≤ 1 := by
          unfold grid
          rw [div_le_one (by positivity)]
          exact_mod_cast (mem_range.mp hj).le
        rw [norm_mul,norm_star,show ‖ph 4 r j‖ = 1 from norm_e _,mul_one]
        exact one_root_action s hN ha hab hb hcap hn hw hw'
      _ = _ := by simp [nsmul_eq_mul]
  rw [norm_mul,show ‖(4:ℂ)‖ = (4:ℝ) by norm_num] at hh
  exact le_of_mul_le_mul_left hh (by norm_num)

theorem freq_root_error (s : Sector) {N a b n : ℕ}
    (hN : 2 ≤ N) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) (hcap : b ≤ N.sqrt)
    (hn : n ∈ live s N a (cut N a)) :
    ‖freq (segment s a b) (arg s N) n - rootFreq s N a b n‖ ≤ 80000*U N := by
  have he : freq (segment s a b) (arg s N) n =
      e (n*shift s) * (∑ m ∈ segment s a b, action (amper s N n) 0 m) := by
    rw [freq,mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [action,← e_add]
    congr 1
    unfold arg hyperbolaPhase amper
    ring
  rw [he,rootFreq,← mul_sub,norm_mul,norm_e,one_mul,segment]
  by_cases h1 : s=1
  · rw [ite_eq_left h1]
    simpa only [owns,ite_eq_left h1,beq_iff_eq] using
      residue_error s hN ha hab hb hcap hn (by norm_num : 1<4)
  rw [ite_eq_right h1]
  by_cases h3 : s=3
  · rw [ite_eq_left h3]
    simpa only [owns,ite_eq_right h1,ite_eq_left h3,beq_iff_eq] using
      residue_error s hN ha hab hb hcap hn (by norm_num : 3<4)
  rw [ite_eq_right h3]
  simpa [owns,h1,h3] using one_root_action s hN ha hab hb hcap hn (le_refl 0) zero_le_one

def rootSine (s : Sector) (N a b : ℕ) : ℝ :=
  ∑ n ∈ live s N a (cut N a),
    sineCoeff (cut N a) n * (rootFreq s N a b n).im

theorem sine_to_root (s : Sector) {N a b : ℕ}
    (hN : 2 ≤ N) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) (hcap : b ≤ N.sqrt) :
    |liveSine s N a b - rootSine s N a b| ≤ 80000*U N*(1+Real.log N) := by
  let K := cut N a
  have hKN := (cut_bounds hN ((hab.trans hcap).trans (Nat.sqrt_le_self _))).1
  have hu : 0 ≤ U N := by unfold U;positivity
  unfold liveSine rootSine
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ live s N a K, 80000*U N*(1/(n:ℝ)) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨⟨h1,h2⟩,_⟩ := mem_live.mp hn
      rw [← mul_sub,abs_mul,← Complex.sub_im,mul_comm]
      exact mul_le_mul ((Complex.abs_im_le_norm _).trans
        (freq_root_error s hN ha hab hb hcap hn)) (sineCoeff_le h1 h2)
          (abs_nonneg _) (by positivity)
    _ ≤ ∑ n ∈ Icc 1 N, 80000*U N*(1/(n:ℝ)) := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro n hn
      exact mem_Icc.mpr ⟨(mem_live.mp hn).1.1,(mem_live.mp hn).1.2.trans hKN⟩
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_Icc_inv_le N (by omega)) (by positivity)

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- RootEquivalence -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


def rootPartial (s : Sector) (N M : ℕ) : ℝ :=
  if M=0 then 0 else rootPartial s N (M/2) + rootSine s N (M/2+1) M
termination_by M
decreasing_by omega

def rootTotal (s : Sector) (N : ℕ) := rootPartial s N N.sqrt
def circleRoot (N : ℕ) : ℝ :=
  -4*(rootTotal 1 N - rootTotal 3 N + rootTotal 4 N - rootTotal 2 N)
def divisorRoot (N : ℕ) : ℝ := -2*rootTotal 0 N
def bothRoots (N : ℕ) : ℝ := max |circleRoot N| |divisorRoot N|

theorem partial_root (s : Sector) {N : ℕ} (hN : 2 ≤ N) :
    ∀ M : ℕ, M ≤ N.sqrt →
      |sinePartial s N M - rootPartial s N M| ≤
        80000*U N*(1+Real.log N)*((Nat.log 2 M:ℝ)+1) := by
  let B := 80000*U N*(1+Real.log N)
  have hB : 0 ≤ B := by
    have hl := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega) : (1:ℝ) ≤ N)
    unfold B U;positivity
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro hM
    change |sinePartial s N M - rootPartial s N M| ≤ B*((Nat.log 2 M:ℝ)+1)
    rw [sinePartial,rootPartial]
    by_cases h0 : M=0
    · subst M;simpa using hB
    rw [ite_eq_right h0,ite_eq_right h0,add_sub_add_comm]
    have h1 := sine_to_root s hN (by omega : 1 ≤ M/2+1) (by omega) (by omega) hM
    by_cases h2 : M=1
    · subst M
      rw [show 1/2 = (0:ℕ) by norm_num,sinePartial,rootPartial]
      simpa [B] using h1
    have hrec := ih (M/2) (by omega) (by omega)
    have hlog : (Nat.log 2 (M/2):ℝ)+1 ≤ Nat.log 2 M := by
      have h3 := Nat.log_pos (by norm_num : 1 < 2) (by omega : 2 ≤ M)
      exact_mod_cast (show Nat.log 2 (M/2)+1 ≤ Nat.log 2 M by rw [Nat.log_div_base];omega)
    refine (abs_add_le _ _).trans ((add_le_add hrec h1).trans ?_)
    change B*((Nat.log 2 (M/2):ℝ)+1)+B ≤ _
    linarith only [mul_le_mul_of_nonneg_left hlog hB]

def dualCost : ℝ := 80000*(2/Real.log 2)

theorem total_root (s : Sector) {N : ℕ} (hN : 2 ≤ N) :
    |sineTotal s N-rootTotal s N| ≤ dualCost*U N*(1+Real.log N)^2 := by
  have hl := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega) : (1:ℝ) ≤ N)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu : 0 ≤ U N := by unfold U;positivity
  have ht : (Nat.log 2 N.sqrt:ℝ)+1 ≤ 2/Real.log 2*(1+Real.log N) := by
    refine (natLog_add_one_le N N.sqrt hN (Nat.sqrt_le_self _)).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine ((partial_root s hN N.sqrt le_rfl).trans
    (mul_le_mul_of_nonneg_left ht (by positivity))).trans_eq ?_
  unfold dualCost;ring

theorem pair_root {N : ℕ} (hN : 2 ≤ N) :
    |circleSine N-circleRoot N| ≤ 16*dualCost*U N*(1+Real.log N)^2 ∧
    |divisorSine N-divisorRoot N| ≤ 2*dualCost*U N*(1+Real.log N)^2 := by
  obtain ⟨h0,h0'⟩ := abs_le.mp (total_root 0 hN)
  obtain ⟨h1,h1'⟩ := abs_le.mp (total_root 1 hN)
  obtain ⟨h2,h2'⟩ := abs_le.mp (total_root 2 hN)
  obtain ⟨h3,h3'⟩ := abs_le.mp (total_root 3 hN)
  obtain ⟨h4,h4'⟩ := abs_le.mp (total_root 4 hN)
  unfold circleSine divisorSine circleRoot divisorRoot
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem root_discrepancy {N : ℕ} (hN : 2 ≤ N) :
    |bothSines N-bothRoots N| ≤ 16*dualCost*U N*(1+Real.log N)^2 := by
  obtain ⟨h1,h2⟩ := pair_root hN
  have hR := abs_le.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans h1)
  have hD := abs_le.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans h2)
  have h0 := (abs_nonneg _).trans h2
  unfold bothSines bothRoots
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,add_max]
    apply max_le
    · exact le_trans (by linarith only [hR.1]) (le_max_left _ _)
    · exact le_trans (by linarith only [hD.1,h0]) (le_max_right _ _)
  · rw [sub_le_iff_le_add,add_max]
    apply max_le
    · exact le_trans (by linarith only [hR.2]) (le_max_left _ _)
    · exact le_trans (by linarith only [hD.2,h0]) (le_max_right _ _)

theorem root_error_eps {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 2 ≤ N →
      |bothErrors N-bothRoots N| ≤ B*(N:ℝ)^(((131:ℝ)/416)+ε) := by
  obtain ⟨C,hC,hc⟩ := sine_error_eps he
  obtain ⟨D,hD,hd⟩ := threshold_le_eps he
  have hf := F₂_pos
  have hg : 0 < dualCost := by
    have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold dualCost;positivity
  refine ⟨C+(16*dualCost/F₂)*D,by positivity,fun N hN => ?_⟩
  have hl := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega) : (1:ℝ) ≤ N)
  have hu : 0 ≤ U N := by unfold U;positivity
  rw [add_mul,mul_assoc (16*dualCost/F₂)]
  refine (abs_sub_le _ (bothSines N) _).trans (add_le_add (hc N hN) ?_)
  refine (root_discrepancy hN).trans ?_
  calc
    _ ≤ 16*dualCost*U N*(1+Real.log N)^3 := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 3)) (by positivity)
    _ = 16*dualCost/F₂ * threshold N := by unfold threshold; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hd N hN) (by positivity)

def RootGridControl : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 23/1248 → ∃ C : ℝ, 0 < C ∧
    ∀ k X : ℕ, X = 2^k → 16 ≤ X → ∀ j ∈ hotGrid X,
      bothRoots (j*mesh X) ≤ C*((j*mesh X:ℕ):ℝ)^(((131:ℝ)/416)+ε)

theorem frozen_iff_root_grid : Frozen ↔ RootGridControl := by
  rw [frozen_iff_hotGridControl]
  constructor
  · intro h ε he hw
    obtain ⟨C,hC,hc⟩ := h ε he hw
    obtain ⟨B,hB,hb⟩ := root_error_eps he
    refine ⟨C+B,by positivity,fun k X hx hX j hj => ?_⟩
    have hlo := (mem_filter.mp hj).2.1
    have hN : 2 ≤ j*mesh X := by omega
    linarith only [hc k X hx hX j hj,(abs_le.mp (hb _ hN)).1]
  · intro h ε he hw
    obtain ⟨C,hC,hc⟩ := h ε he hw
    obtain ⟨B,hB,hb⟩ := root_error_eps he
    refine ⟨C+B,by positivity,fun k X hx hX j hj => ?_⟩
    have hlo := (mem_filter.mp hj).2.1
    have hN : 2 ≤ j*mesh X := by omega
    linarith only [hc k X hx hX j hj,(abs_le.mp (hb _ hN)).2]

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
