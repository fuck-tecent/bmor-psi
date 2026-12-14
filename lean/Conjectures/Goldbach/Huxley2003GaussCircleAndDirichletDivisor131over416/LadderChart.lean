import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.CrestRibbon

/-!
Unified chart for the two parts of Farey dissection. With u^200 the
physical length and u^115 the required gain, the secondary scales m,l,g,h
track the two changes of frame. This file verifies the cubic/shear, lattice
tube and Taylor-remainder hypotheses, including the integer roundings.
-/

/- LadderCore2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Rider

namespace Extreme

open Crest
variable {D R t V u m l g h p j : ℝ} {M L : ℕ} {J : Finset Rider} {X : Rider}


/-- Natural monomial coordinates for both Farey charts. The physical
length is u^200; the desired gain is u^115. -/
structure Core (D t V u : ℝ) : Prop where
  base : 1≤ D
  thick : 10≤ u
  fit : u^570≤ V
  broad : D≤ V*u^120
  low : V^4/64 ≤ t*u^200
  high : t*u^200≤ V^4

structure Chart (D R t V u m l g h : ℝ) (M L : ℕ) : Prop extends Core D t V u where
  radius : 2≤ R
  square : D*R^2*m^2=V^2
  expand : 1≤ g
  ceiling : g≤ u^59
  height : 1≤ h
  level : h≤ g
  mp : 1/g≤ m
  lp : 1/g≤ l
  size : m≤ 2*g^2
  top : l≤ 2
  balance : 1/h^2≤ m*l
  ml : u^200*m≤ M
  mh : (M:ℝ)≤ 2*u^200*m
  ll : u^200*l/2≤ L
  lh : (L:ℝ)≤ 2*u^200*l
  order : L≤ M

structure Weight (m l g h p j : ℝ) : Prop where
  prime : 1≤ p
  card : 1≤ j
  full : m*l≤ 4*j
  quarter : (m*l)^2*h≤ 16*p
  triple : (m*l)^3≤ 64*p
  fourth : m^4*g^2≤ 16*p
  light : p*m^2*l^6≤ 256*j^2
  spin : p*g*l^4≤ 16*j^2
  broad : p≤ 4*m^2*j^2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem Core.one (b : Core D t V u) : 1≤ u := by linarith only [b.thick]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem Core.v (b : Core D t V u) : 1≤ V := (one_le_pow₀ b.one).trans b.fit
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
theorem Core.time (b : Core D t V u) : 0< t := by
  have hs := b.v
  have hu := b.one
  exact pos_of_mul_pos_left ((by positivity : 0< V^4/64).trans_le b.low) (by positivity)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem Core.up (b : Core D t V u) : t≤ V^4/u^200 := by
  have hu := b.one
  exact (le_div_iff₀ (by positivity)).mpr b.high

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem Core.down (b : Core D t V u) : V^4/64/u^200≤ t := by
  have hu := b.one
  exact (div_le_iff₀ (by positivity)).mpr b.low

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem Core.big (b : Core D t V u) : 10^20≤ V :=
  (by gcongr <;> norm_num : (10:ℝ)^20≤ 10^570).trans ((pow_le_pow_left₀
    (by norm_num) b.thick 570).trans b.fit)

def weight (V m l : ℝ) := V*m^2*l^2
def baseDepth (V m l : ℝ) := weight V m l/32768
def aliasGain (D V u g : ℝ) := D/(V*u^28*g)
def saving (u g : ℝ) := u^112/g^2

namespace Chart
variable (b : Chart D R t V u m l g h M L)
include b

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem mpos : 0< m := (by have := b.expand;positivity : 0< 1/g).trans_le b.mp
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem lpos : 0< l := (by have := b.expand;positivity : 0< 1/g).trans_le b.lp
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem height_cap : h≤ u^59 := b.level.trans b.ceiling

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem mwide : u^141≤ M := by
  have hu := b.one
  have hg := b.expand
  calc
    _ = u^200*(1/u^59) := by field_simp
    _ ≤ u^200*m := by gcongr;exact (one_div_le_one_div_of_le
      (zero_lt_one.trans_le hg) b.ceiling).trans b.mp
    _ ≤ _ := b.ml

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem lwide : u^141/2≤ L := by
  have hu := b.one
  have hg := b.expand
  calc
    _ = u^200*(1/u^59)/2 := by field_simp
    _ ≤ u^200*l/2 := by gcongr;exact (one_div_le_one_div_of_le
      (zero_lt_one.trans_le hg) b.ceiling).trans b.lp
    _ ≤ _ := b.ll

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem length : 1≤ L := by
  have h1 := pow_le_pow_left₀ (by norm_num) b.thick 141
  have h2 : (1:ℝ)≤ L := by linarith only [b.lwide,h1]
  exact_mod_cast h2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem mupper : (M:ℝ)≤ V := by
  have hu := b.one
  have hg := b.expand
  calc
    _ ≤ 2*u^200*(2*(u^59)^2) := b.mh.trans (by
      gcongr
      exact b.size.trans (by gcongr;exact b.ceiling))
    _ = 4*u^318 := by ring
    _ ≤ u^252*u^318 := by
      have h := b.thick.trans (le_self_pow₀ hu (by decide : 252≠(0:ℕ)))
      gcongr;linarith
    _ = u^570 := by ring
    _ ≤ _ := b.fit

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem depth_min : u^570/h^4 ≤ weight V m l := by
  have hu := b.one
  have hh := b.height
  have hv := b.v
  calc
    _ = u^570*(1/h^2)^2 := by ring
    _ ≤ V*(m*l)^2 := by gcongr;exact b.fit;exact b.balance
    _ = _ := by rw [weight];ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem span_min : u^334≤ weight V m l := by
  have hu := b.one
  have hh := b.height
  refine le_trans ?_ b.depth_min
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ u^334*(u^59)^4 := by gcongr;exact b.height_cap
    _ = _ := by ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem depth_big : 10^20≤ weight V m l :=
  (by gcongr <;> norm_num : (10:ℝ)^20≤ 10^334).trans
    ((pow_le_pow_left₀ (by norm_num) b.thick 334).trans b.span_min)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem below : baseDepth V m l≤ D*R^2 := by
  have hu := b.one
  have hh := b.height
  have hv := b.v
  have hm := b.mpos
  have hl := b.lpos
  have hg := b.expand
  have h1 : m^4*l^2≤ 32768*V := by
    calc
      _ ≤ (2*(u^59)^2)^4*2^2 := by
        gcongr
        · exact b.size.trans (by gcongr;exact b.ceiling)
        exact b.top
      _ = 64*u^472 := by ring
      _ ≤ 32768*V := by
        have hh := (pow_le_pow_right₀ hu (by decide : 472≤(570:ℕ))).trans b.fit
        linarith only [hh,hv]
  apply le_of_mul_le_mul_right _ (show 0< m^2 by positivity)
  rw [b.square,baseDepth,weight]
  linarith only [mul_le_mul_of_nonneg_left h1 (show 0≤ V by positivity)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem depth_upper : weight V m l ≤ 32768*V^2 := by
  have hm := b.mpos
  have hl := b.lpos
  have hv := b.v
  have hu := b.one
  have hg := b.expand
  calc
    _ ≤ V*(2*(u^59)^2)^2*2^2 := by
      unfold weight
      gcongr
      · exact b.size.trans (by gcongr;exact b.ceiling)
      exact b.top
    _ = 16*V*u^236 := by ring
    _ ≤ 32768*V^2 := by
      have hh := (pow_le_pow_right₀ hu (by decide : 236≤(570:ℕ))).trans b.fit
      linarith only [mul_le_mul_of_nonneg_left hh (show 0≤ V by positivity),sq_nonneg V]

end Chart


end Extreme

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- LadderGuard2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Rider

namespace Extreme

open Crest
variable {D R t V u m l g h p j : ℝ} {M L : ℕ} {J : Finset Rider} {X : Rider}

namespace Chart
variable (b : Chart D R t V u m l g h M L)
include b


set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem gain_positive : 0< aliasGain D V u g := by
  have hd := b.base
  have hv := b.v
  have hu := b.one
  have hg := b.expand
  unfold aliasGain;positivity

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem gain_max : aliasGain D V u g≤ u^92 := by
  have hv := b.v
  have hu := b.one
  have hg := b.expand
  rw [aliasGain,div_le_iff₀ (by positivity)]
  calc
    _ ≤ V*u^120 := b.broad
    _ ≤ V*u^120*g := le_mul_of_one_le_right (by positivity) hg
    _ = _ := by ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem slim : (aliasGain D V u g)^2 ≤ D*R := by
  have hD := b.base
  have hR := b.radius
  have hd := b.mpos
  have hu := b.one
  have hv := b.v
  have hg := b.expand
  have h1 : D*R^2*m^2 ≤ (D*R*m)^2 := by
    linarith only [mul_le_mul_of_nonneg_right hD (show 0≤ D*R^2*m^2 by positivity)]
  rw [b.square] at h1
  have h2 := le_of_sq_le_sq h1 (show 0≤ D*R*m by positivity)
  refine (pow_le_pow_left₀ b.gain_positive.le b.gain_max _).trans ?_
  apply le_of_mul_le_mul_right _ hd
  calc
    _ ≤ (u^92)^2*(2*(u^59)^2) := by
      gcongr;exact b.size.trans (by gcongr;exact b.ceiling)
    _ = 2*u^302 := by ring
    _ ≤ u^268*u^302 := by
      have h := b.thick.trans (le_self_pow₀ hu (by decide : 268≠(0:ℕ)))
      gcongr;linarith
    _ = u^570 := by ring
    _ ≤ _ := b.fit.trans h2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem guard_floor : (aliasGain D V u g)^4 * D^3 ≤ 10^40*t^2 := by
  have hD := b.base
  have hu := b.one
  have hv := b.v
  have hg := b.gain_positive
  have ht := b.time
  have h1 : u^1128≤ V^5 := by
    calc
      _ ≤ u^2850 := pow_le_pow_right₀ hu (by decide)
      _ = (u^570)^5 := by ring
      _ ≤ _ := by gcongr;exact b.fit
  calc
    _ ≤ (u^92)^4*(V*u^120)^3 := by gcongr;exact b.gain_max;exact b.broad
    _ = u^1128*V^3/u^400 := by field_simp
    _ ≤ V^5*V^3/u^400 := by gcongr
    _ = 64^2*(V^4/64/u^200)^2 := by field_simp
    _ ≤ 10^40*t^2 := by gcongr;norm_num;exact b.down

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem mass_id : D^7*R^4=D^5*V^4/m^4 := by
  have hm := b.mpos
  have he := congrArg (fun z : ℝ => z^2) b.square
  rw [eq_div_iff (by positivity)]
  linear_combination D^5*he

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem guard_ceiling :
    8*(aliasGain D V u g)^14*t^2*(buck D (baseDepth V m l))^2≤ 10^120*D^7*R^4 := by
  have hD := b.base
  have hu := b.one
  have hv := b.v
  have hg := b.expand
  have hl := b.lpos
  have hm := b.mpos
  have ht := b.time
  have h1 : D^11 ≤ V^12*u^792*g^14*l^4 := by
    have h2 : u^528≤ V := (pow_le_pow_right₀ hu (by decide)).trans b.fit
    have h3 : 1≤ g*l := (div_le_iff₀ (by positivity)).mp b.lp |>.trans_eq (mul_comm _ _)
    calc
      _ ≤ (V*u^120)^11 := by gcongr;exact b.broad
      _ = V^11*u^792*u^528 := by ring
      _ ≤ V^11*u^792*V := by gcongr
      _ = V^12*u^792 := by ring
      _ ≤ V^12*u^792*(g^10*(g*l)^4) :=
        le_mul_of_one_le_right (by positivity)
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hg) (one_le_pow₀ h3))
      _ = _ := by ring
  rw [mul_assoc (10^120:ℝ),b.mass_id]
  calc
    _ ≤ 8*(aliasGain D V u g)^14*(V^4/u^200)^2*(buck D (baseDepth V m l))^2 := by
      gcongr;exact b.up
    _ = (8*128^2*32768^2)*(D^5*V^4/m^4)*(D^11/(V^12*u^792*g^14*l^4)) := by
      unfold aliasGain buck baseDepth weight
      field_simp
    _ ≤ (10^120)*(D^5*V^4/m^4)*1 := by
      gcongr
      · norm_num
      exact (div_le_one (by positivity)).mpr h1
    _ = _ := mul_one _

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem guard : Guard D R t (aliasGain D V u g) M (buck D (baseDepth V m l)) := by
  have hu := b.one
  have hv := b.v
  have hd := b.base
  have hb := b.depth_big
  refine ⟨hd,by linarith only [b.radius],b.time,b.gain_positive,?_,
    b.gain_max.trans ((pow_le_pow_right₀ hu (by decide)).trans b.mwide),b.slim,?_,
    b.guard_ceiling,b.guard_floor⟩
  · unfold buck baseDepth;positivity
  rw [buck,baseDepth,←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hb (show 0≤ D by positivity),hd]

end Chart

end Extreme

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- LadderNet2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Rider

namespace Extreme

open Crest
variable {D R t V u m l g h p j : ℝ} {M L : ℕ} {J : Finset Rider} {X : Rider}


def depthBudget (V m l : ℝ) := ⌈10^7*weight V m l⌉₊
def depthSteps (V m l : ℝ) := ⌈Real.sqrt (depthBudget V m l)⌉₊
def bins (M L : ℕ) (V m l : ℝ) := ⌈(depthSteps V m l:ℝ)*L/M⌉₊

variable {h₀ : ℝ}
namespace Chart
variable (b : Chart D R t V u m l g h M L)
include b


set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem budget :
    10^7*weight V m l ≤ (depthBudget V m l:ℝ) ∧
    (depthBudget V m l:ℝ)≤ 2*(10^7*weight V m l) :=
  ceil_active (by linarith only [b.depth_big])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem cost : weight V m l ≤ (depthBudget V m l:ℝ) := by
  linarith only [b.depth_big,b.budget.1]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem count : 1≤ depthBudget V m l := by
  have h : (1:ℝ)≤ depthBudget V m l := by linarith only [b.cost,b.depth_big]
  exact_mod_cast h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem steps : (depthBudget V m l:ℝ)≤(depthSteps V m l:ℝ)^2 ∧
    (depthSteps V m l:ℝ)^2≤ 4*depthBudget V m l := by
  obtain ⟨h1,h2⟩ := ceil_active (Real.one_le_sqrt.mpr
    (by exact_mod_cast b.count : (1:ℝ)≤ depthBudget V m l))
  constructor
  · exact (Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) (depthBudget V m l))).symm.le.trans
      (pow_le_pow_left₀ (by positivity) h1 _)
  refine (pow_le_pow_left₀ (by positivity) h2 2).trans_eq ?_
  rw [mul_pow,Real.sq_sqrt (by positivity)];norm_num

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem period : u^285*(m*l)≤ depthSteps V m l := by
  have hh := b.lpos
  have hm := b.mpos
  have hv := b.v
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = u^570*m^2*l^2 := by ring
    _ ≤ weight V m l := by unfold weight;gcongr;exact b.fit
    _ ≤ _ := b.cost.trans b.steps.1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem period_min : u^285/h^2≤ depthSteps V m l := by
  have hh := b.height
  have hu := b.one
  rw [div_eq_mul_one_div]
  exact (mul_le_mul_of_nonneg_left b.balance (by positivity)).trans b.period

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem period_long : 16≤ depthSteps V m l := by
  have hb : (16:ℝ)≤ depthSteps V m l := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [b.depth_big,b.cost,b.steps.1]
  exact_mod_cast hb

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem large : u^285*l^2≥ 4 := by
  have hg := b.expand
  have hu := b.one
  have h1 : 1/u^59 ≤ l :=
    (one_div_le_one_div_of_le (zero_lt_one.trans_le hg) b.ceiling).trans b.lp
  calc
    (4:ℝ) ≤ u^167 := (by linarith only [b.thick] : 4≤ u).trans
      (le_self_pow₀ hu (by decide))
    _ = u^285*(1/u^59)^2 := by field_simp
    _ ≤ _ := by gcongr

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem sweep : (M:ℝ) ≤ (depthSteps V m l:ℝ)*L := by
  have hm := b.mpos
  have hl := b.lpos
  have hu := b.one
  refine b.mh.trans ?_
  calc
    _ = (u^200*m/2)*4 := by ring
    _ ≤ (u^200*m/2)*(u^285*l^2) := mul_le_mul_of_nonneg_left b.large (by positivity)
    _ = (u^285*(m*l))*(u^200*l/2) := by ring
    _ ≤ _ := by gcongr;exact b.period;exact b.ll

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem patches :
    1≤ bins M L V m l ∧ depthSteps V m l*L≤ M*bins M L V m l ∧
    M*bins M L V m l≤ 2*depthSteps V m l*L := by
  have hM := b.length.trans b.order
  have ht : (1:ℝ)≤(depthSteps V m l:ℝ)*L/M := (one_le_div (by positivity)).mpr b.sweep
  obtain ⟨h1,h2⟩ := ceil_active ht
  change _≤(bins M L V m l:ℝ) at h1
  change (bins M L V m l:ℝ)≤_ at h2
  rw [div_le_iff₀ (by positivity),mul_comm (bins M L V m l:ℝ)] at h1
  rw [←mul_div_assoc,le_div_iff₀ (by positivity),mul_comm (bins M L V m l:ℝ),←mul_assoc] at h2
  have h0 : (1:ℝ)≤ bins M L V m l := ht.trans (Nat.le_ceil _)
  exact ⟨by exact_mod_cast h0,by exact_mod_cast h1,by exact_mod_cast h2⟩

def net : Loom where
  M := M
  L := L
  Z := depthBudget V m l
  S := depthSteps V m l
  W := bins M L V m l
  length := b.length
  long := b.order
  budget := b.count
  depth := le_trans (by decide : 1≤ 16) b.period_long
  gridCount := b.patches.1
  gradual := by exact_mod_cast b.steps.1
  balance := by exact_mod_cast b.steps.2
  spread := b.patches.2.1
  tight := b.patches.2.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem flux : u^115*(m*l)^4≤ 100000*V^3 := by
  have hm := b.mpos
  have hl := b.lpos
  have hu := b.one
  have hv := b.v
  have hg := b.expand
  calc
    _ ≤ u^115*((2*(u^59)^2)*2)^4 := by
      gcongr
      · exact b.size.trans (by gcongr;exact b.ceiling)
      exact b.top
    _ = 256*u^587 := by ring
    _ ≤ 100000*(u^570)^3 := by
      rw [←pow_mul]
      gcongr <;> norm_num
    _ ≤ _ := by gcongr;exact b.fit

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
omit b in
theorem root_level (h : Chart D R t V u m l g h₀ M L) (hx : Mark D R X) :
    V/(8*m)≤ Real.sqrt X.level ∧ Real.sqrt X.level≤ 8*V/m := by
  have hd := h.base
  have hv := h.v
  have hm := h.mpos
  have hr := h.radius
  have hD : 0< D := by linarith
  obtain ⟨h1,h2⟩ := hx.level_box (by linarith) hD
  constructor
  · apply Real.le_sqrt_of_sq_le
    rw [div_pow,div_le_iff₀ (by positivity),←h.square]
    exact (mul_le_mul_of_nonneg_right (by linarith [show 0≤ D*R^2 by positivity] :
      D*R^2≤ 64*X.level) (sq_nonneg m)).trans_eq (by ring)
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [div_pow,le_div_iff₀ (by positivity),mul_pow,←h.square]
    exact (mul_le_mul_of_nonneg_right h2 (sq_nonneg m)).trans_eq (by ring)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
omit b in
theorem depths (h : Chart D R t V u m l g h₀ M L) (hx : Mark D R X) :
    V*m^2*l^2/32768≤ depth (depthScale t M L) X ∧
    depth (depthScale t M L) X≤ 16384*V*m^2*l^2 := by
  have hm := h.mpos
  have hl := h.lpos
  have hv := h.v
  have hu := h.one
  have ht := h.time.le
  have hM : (0:ℝ)< M := (show 0<(u^200)*m by positivity).trans_le h.ml
  obtain ⟨h0,h1⟩ := h.root_level hx
  have hs : 0< Real.sqrt X.level := lt_of_lt_of_le (by positivity) h0
  unfold depth depthScale
  rw [div_div,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · calc
      _ ≤ V*m^2*l^2/32768*(2*(u^200)*m*(8*V/m)^3) := by gcongr;exact h.mh
      _ = 8*((u^200)*l/2)^2*(V^4/64/(u^200)) := by field_simp;ring
      _ ≤ _ := by
        gcongr
        · exact h.ll
        · exact (div_le_iff₀ (by positivity)).mpr h.low
  · calc
      _ ≤ 8*(2*(u^200)*l)^2*(V^4/(u^200)) := by
        gcongr
        · exact h.lh
        · exact (le_div_iff₀ (by positivity)).mpr h.high
      _ = 16384*V*m^2*l^2*((u^200)*m*(V/(8*m))^3) := by field_simp;norm_num
      _ ≤ _ := by gcongr;exact h.ml

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
omit b in
theorem tail (h : Chart D R t V u m l g h₀ M L) (hx : Mark D R X) :
    128*t*(L:ℝ)^4/((Real.sqrt X.level)^7*M^3) ≤ 10^15/(u^115) := by
  have hm := h.mpos
  have hl := h.lpos
  have hv := h.v
  have hu := h.one
  have ht := h.time.le
  have hM : (0:ℝ)< M := (show 0<(u^200)*m by positivity).trans_le h.ml
  obtain ⟨h0,_⟩ := h.root_level hx
  have hs : 0< Real.sqrt X.level := lt_of_lt_of_le (by positivity) h0
  calc
    _ ≤ 128*t*(2*(u^200)*l)^4/((V/(8*m))^7*((u^200)*m)^3) := by gcongr;exact h.lh;exact h.ml
    _ = (128*2^4*8^7)*(t*(u^200))*(m*l)^4/V^7 := by field_simp
    _ ≤ (128*2^4*8^7)*V^4*(m*l)^4/V^7 := by gcongr _ * ?_ * _ / _;exact h.high
    _ = (128*2^4*8^7)*(m*l)^4/V^3 := by field_simp
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [h.flux,show 0≤ V^3 by positivity]

end Chart

end Extreme

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- LadderZoom2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Rider

namespace Extreme

open Crest
variable {D R t V u m l g h p j : ℝ} {M L : ℕ} {J : Finset Rider} {X : Rider}

namespace Chart
variable (b : Chart D R t V u m l g h M L)
include b


set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem gain : 0< saving u g := by
  have hg := b.expand
  have hu := b.one
  unfold saving;positivity

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem ceiling_gain :
    (saving u g)^9*M^6 ≤ (weight V m l)^4 := by
  have hu := b.one
  have hg := b.expand
  have hv := b.v
  have hm := b.mpos
  have hl := b.lpos
  have h1 : 1≤ g*m := ((div_le_iff₀ (by positivity)).mp b.mp).trans_eq (mul_comm _ _)
  have h2 : 1≤ g*l := ((div_le_iff₀ (by positivity)).mp b.lp).trans_eq (mul_comm _ _)
  have hh : 1≤ g^18*m^2*l^8 :=
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hg : 1≤ g^8) (one_le_pow₀ h1 : 1≤(g*m)^2))
      (one_le_pow₀ h2 : 1≤(g*l)^8)).trans_eq (by ring)
  have h3 : 64*u^2208≤ V^4 := by
    calc
      _ ≤ u^72*u^2208 := by
        have h4 : 64≤ u^72 := (by norm_num : (64:ℝ)≤ 10^2).trans
          ((pow_le_pow_left₀ (by norm_num) b.thick 2).trans (pow_le_pow_right₀ hu (by decide)))
        gcongr
      _ = (u^570)^4 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) b.fit _
  have hs := b.gain
  calc
    _ ≤ (saving u g)^9*(2*u^200*m)^6 := by gcongr;exact b.mh
    _ = (64*u^2208)*m^6/g^18 := by unfold saving;field_simp;norm_num
    _ ≤ V^4*(g^18*m^2*l^8)*m^6/g^18 := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (h3.trans (le_mul_of_one_le_right (by positivity) hh)) (by positivity)) (by positivity)
    _ = _ := by unfold weight;ring_nf;field_simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem broad_gain : (saving u g)^3*M≤ weight V m l := by
  have hu := b.one
  have hg := b.expand
  have hv := b.v
  have hm := b.mpos
  have hl := b.lpos
  have h1 : 1≤ g*m := ((div_le_iff₀ (by positivity)).mp b.mp).trans_eq (mul_comm _ _)
  have h2 : 1≤ g*l := ((div_le_iff₀ (by positivity)).mp b.lp).trans_eq (mul_comm _ _)
  have hh : 1≤ g^6*m*l^2 :=
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hg : 1≤ g^3) h1)
      (one_le_pow₀ h2 : 1≤(g*l)^2)).trans_eq (by ring)
  have h3 : 2*u^536≤ V := by
    calc
      _ ≤ u^34*u^536 := by
        have h4 := b.thick.trans (le_self_pow₀ hu (by decide : 34≠(0:ℕ)))
        gcongr;linarith
      _ = u^570 := by ring
      _ ≤ _ := b.fit
  have hs := b.gain
  calc
    _ ≤ (saving u g)^3*(2*u^200*m) := by gcongr;exact b.mh
    _ = (2*u^536)*m/g^6 := by unfold saving;field_simp
    _ ≤ V*(g^6*m*l^2)*m/g^6 := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (h3.trans (le_mul_of_one_le_right (by positivity) hh)) (by positivity)) (by positivity)
    _ = _ := by unfold weight;ring_nf;field_simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem flat_gain : saving u g*M^2≤ weight V m l := by
  have hu := b.one
  have hg := b.expand
  have hv := b.v
  have hm := b.mpos
  have hl := b.lpos
  have h2 : 1≤ g*l := ((div_le_iff₀ (by positivity)).mp b.lp).trans_eq (mul_comm _ _)
  have h3 : 4*u^512≤ V := by
    calc
      _ ≤ u^58*u^512 := by
        have h4 := b.thick.trans (le_self_pow₀ hu (by decide : 58≠(0:ℕ)))
        gcongr;linarith
      _ = u^570 := by ring
      _ ≤ _ := b.fit
  have hs := b.gain
  calc
    _ ≤ saving u g*(2*u^200*m)^2 := by gcongr;exact b.mh
    _ = (4*u^512)*m^2/g^2 := by unfold saving;field_simp;norm_num
    _ ≤ V*(g*l)^2*m^2/g^2 := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (h3.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h2))) (by positivity)) (by positivity)
    _ = _ := by unfold weight;ring_nf;field_simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem zoom : Bow.Zoom b.net.M b.net.Z (saving u g) := by
  have hg := b.expand
  have hw := b.depth_big
  have hu := b.one
  refine ⟨b.net.hm,b.net.hz,b.gain,b.ceiling_gain.trans (pow_le_pow_left₀ (by positivity) b.cost 4),
    b.broad_gain.trans b.cost,b.flat_gain.trans b.cost,?_⟩
  exact (div_le_self (by positivity : 0≤ u^112) (one_le_pow₀ hg : 1≤ g^2)).trans
    ((pow_le_pow_right₀ hu (by decide)).trans b.mwide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem scope {Q σ : ℤ} (hj : Fleet D R J) (hs : |σ|=1)
    (hq : ∀ x ∈ J,Ready Q σ x) :
    Scope b.net J σ D R t (baseDepth V m l) (aliasGain D V u g) := by
  have hw := b.depth_big
  have hr := b.radius
  have hd := b.base
  refine ⟨hj,hs,b.guard,by unfold baseDepth;positivity,b.below,
    fun _ hx => (b.depths (hj.mark _ hx)).1,?_,?_,b.period_long⟩
  · intro x hx
    refine (b.depths (hj.mark _ hx)).2.trans ?_
    change _≤(depthBudget V m l:ℝ)
    unfold weight at hw
    have hh := b.budget.1
    unfold weight at hh
    linarith only [hw,hh]
  intro x hx
  have hm := hj.mark _ hx
  have hh : 2≤ x.q := by exact_mod_cast b.radius.trans hm.qlo
  have hb : 0< x.b := by exact_mod_cast hm.bpos (by linarith only [hr]) (by positivity)
  exact ((hq x hx).lean_box hh hb).2.2

end Chart

end Extreme

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
