import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.LadderChart

/-!
Terminal angular scale h/u^88 and split angular resolution. The cut, area,
restricted fourth moment, return congestion, cropped polygon and accumulated
Taylor costs are accounted for separately. The two Mellin-free Farey charts
both pay V^2 u^285 up to a fixed logarithmic power.
-/

/- LadderSteps2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Rider

namespace Extreme

open Crest
variable {D R t V u m l g h p j : ℝ} {M L : ℕ} {J : Finset Rider} {X : Rider}

def brace (h : ℝ) := Real.sqrt (Real.sqrt h)
def slices (u h : ℝ) := ⌊u^22/brace h⌋₊
def terminal (u h : ℝ) := Nat.log 2 ⌊u^88/h⌋₊
def threshold (u h : ℝ) := u^285 / slices u h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem snap {x : ℝ} (hx : 1≤ x) :
    1≤⌊x⌋₊ ∧ x/2≤(⌊x⌋₊:ℝ) ∧ (⌊x⌋₊:ℝ)≤ x := by
  have h1 : 1≤⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have h2 : (1:ℝ)≤⌊x⌋₊ := by exact_mod_cast h1
  exact ⟨h1,by linarith only [Nat.lt_floor_add_one x,h2],Nat.floor_le (by positivity)⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem snap_pow {x : ℝ} (hx : 1≤ x) :
    16/x≤ stepWidth (Nat.log 2 ⌊x⌋₊) ∧ stepWidth (Nat.log 2 ⌊x⌋₊)≤ 32/x := by
  obtain ⟨h1,_,h2⟩ := snap hx
  have h3 : (2:ℝ)^Nat.log 2 ⌊x⌋₊ ≤ (⌊x⌋₊:ℝ) :=
    by exact_mod_cast Nat.pow_log_le_self 2 (by omega : ⌊x⌋₊≠0)
  have h4 : (⌊x⌋₊:ℝ)+1≤(2:ℝ)^(Nat.log 2 ⌊x⌋₊+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1< 2) ⌊x⌋₊)
  rw [pow_succ] at h4
  unfold stepWidth
  refine ⟨div_le_div_of_nonneg_left (by norm_num) (by positivity) (h3.trans h2),?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h4,Nat.lt_floor_add_one x]

namespace Chart
variable (b : Chart D R t V u m l g h M L)
include b


set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem support : 1≤ brace h ∧ brace h≤ u^15 ∧ brace h ^ 4 = h := by
  have hh := b.height
  have hu := b.one
  have e : brace h ^ 4 = h := by
    rw [brace,show 4=2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
  have hp : 0≤ brace h := Real.sqrt_nonneg _
  refine ⟨?_,?_,e⟩
  · exact le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) hp (by simpa [e] using hh)
  · apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) (by positivity)
    rw [e,←pow_mul]
    exact b.height_cap.trans (pow_le_pow_right₀ hu (by decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem cuts :
    1≤ slices u h ∧ u^22/brace h/2≤(slices u h:ℝ) ∧ (slices u h:ℝ)≤ u^22/brace h ∧
    ⌊u^7⌋₊≤ slices u h := by
  have hu := b.one
  obtain ⟨hc,hd,_⟩ := b.support
  have hl : u^7≤ u^22/brace h := by
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hd (by positivity : 0≤ u^7)).trans_eq (by ring)
  obtain ⟨hj,hj',hj''⟩ := snap ((one_le_pow₀ hu).trans hl)
  exact ⟨hj,hj',hj'',Nat.floor_mono hl⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem cut4 : u^88/(16*h) ≤ (slices u h:ℝ)^4 ∧
    (slices u h:ℝ)^4 ≤ u^88/h := by
  have hu := b.one
  have hh := b.height
  obtain ⟨hc,_,he⟩ := b.support
  obtain ⟨_,hp,hq,_⟩ := b.cuts
  constructor
  · refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hp 4)
    rw [div_pow,div_pow,he,←pow_mul]
    norm_num [div_div_eq_mul_div];field_simp;exact le_rfl
  · refine (pow_le_pow_left₀ (by positivity) hq 4).trans_eq ?_
    rw [div_pow,he,←pow_mul]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem small_slice : (slices u h:ℝ) ≤ u^22 :=
  b.cuts.2.2.1.trans (div_le_self (by have := b.one;positivity) b.support.1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem resolution : 16*h/u^88 ≤ stepWidth (terminal u h) ∧
    stepWidth (terminal u h) ≤ 32*h/u^88 := by
  have hu := b.one
  have hh := b.height
  have h1 : 1≤ u^88/h := by
    rw [one_le_div (by positivity)]
    exact b.height_cap.trans (pow_le_pow_right₀ hu (by decide))
  rw [terminal]
  obtain ⟨h2,h3⟩ := snap_pow h1
  exact ⟨le_trans (by field_simp;exact le_rfl) h2,h3.trans_eq (by field_simp)⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem meter : (slices u h:ℝ)*threshold u h=u^285 := by
  have h1 := b.cuts.1
  exact mul_div_cancel₀ _ (by positivity)

end Chart


end Extreme

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- LadderProfile -/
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
set_option maxHeartbeats 720000 in
theorem surface : b.net.area ≤ 4*u^400*(m*l) := by
  refine (mul_le_mul b.mh b.lh (by positivity)
    (by have := b.one;have := b.mpos;positivity)).trans_eq ?_
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem covered : b.net.area ≤ 16*u^518 := by
  have hu := b.one
  have hg := b.expand
  have hl := b.lpos
  have hm := b.mpos
  calc
    _ ≤ 4*u^400*(m*l) := b.surface
    _ ≤ 4*u^400*(2*(u^59)^2*2) := by
      gcongr
      · exact b.size.trans (by gcongr;exact b.ceiling)
      · exact b.top
    _ = _ := by ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem tall : 0< threshold u h := by
  have h1 := b.cuts.1
  have hu := b.one
  unfold threshold;positivity

set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem broad_area : 10^11*b.net.area≤(slices u h:ℝ)*(threshold u h)^2 := by
  have hu := b.one
  have h0 := b.cuts.1
  have h1 : 10^11*16≤ u^30 := by
    refine (by norm_num : (10:ℝ)^11*16≤ 10^30).trans (pow_le_pow_left₀ (by norm_num) b.thick _)
  calc
    _ ≤ 10^11*(16*u^518) := by gcongr;exact b.covered
    _ = (10^11*16)*u^518 := by ring
    _ ≤ u^30*u^518 := by gcongr
    _ = u^570/u^22 := by field_simp
    _ ≤ u^570/(slices u h:ℝ) := by gcongr;exact b.small_slice
    _ = _ := by unfold threshold;field_simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem first_aperture : 1/(b.net.S:ℝ)*(slices u h:ℝ)^3≤(h/(2*u^60))^3 := by
  have hu := b.one
  have hh := b.height
  have hs : u^285/h^2 ≤ (b.net.S:ℝ) := b.period_min
  calc
    _ ≤ 1/(u^285/h^2)*(u^22)^3 := by gcongr;exact b.small_slice
    _ = h^2/u^219 := by field_simp
    _ ≤ _ := by
      have hd : 8≤ h*u^39 :=
        (by linarith only [b.thick] : (8:ℝ)≤ u).trans
          ((le_self_pow₀ hu (by decide)).trans (le_mul_of_one_le_left (by positivity) hh))
      field_simp
      norm_num
      exact hd

set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem first_length : (slices u h:ℝ)^3≤(L:ℝ)*(h/(2*u^60)) := by
  have hu := b.one
  have hh := b.height
  calc
    _ ≤ (u^22)^3 := by gcongr;exact b.small_slice
    _ ≤ (u^141/2)*(h/(2*u^60)) := by
      have hd : 4≤ u^15*h :=
        (by linarith only [b.thick] : (4:ℝ)≤ u).trans
          ((le_self_pow₀ hu (by decide)).trans (le_mul_of_one_le_right (by positivity) hh))
      field_simp
      linarith only [hd]
    _ ≤ _ := by gcongr;exact b.lwide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem first_fee : h/(2*u^60)*(slices u h:ℝ)^4≤ 8*(⌊u^7⌋₊:ℝ)^4 := by
  have hu := b.one
  have hh := b.height
  have hs := (snap (one_le_pow₀ hu : 1≤ u^7)).2.1
  calc
    _ ≤ h/(2*u^60)*(u^88/h) := by gcongr;exact b.cut4.2
    _ = 8*(u^7/2)^4 := by field_simp;norm_num
    _ ≤ _ := by gcongr

set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem last_aperture : 1/(b.net.S:ℝ)*(⌊u^7⌋₊:ℝ)^3≤ stepWidth (terminal u h)^3 := by
  have hu := b.one
  have hh := b.height
  have hs : u^285/h^2 ≤ (b.net.S:ℝ) := b.period_min
  calc
    _ ≤ 1/(u^285/h^2)*(u^7)^3 := by gcongr;exact Nat.floor_le (by positivity)
    _ ≤ (16*h/u^88)^3 := by field_simp;linarith only [hh]
    _ ≤ _ := by gcongr;exact b.resolution.1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem last_length : (⌊u^7⌋₊:ℝ)^3≤(L:ℝ)*stepWidth (terminal u h) := by
  have hu := b.one
  have hh := b.height
  calc
    _ ≤ (u^7)^3 := by gcongr;exact Nat.floor_le (by positivity)
    _ ≤ (u^141/2)*(16*h/u^88) := by
      have hd : 1≤ u^32*h := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu) hh
      field_simp;linarith only [hd]
    _ ≤ _ := mul_le_mul b.lwide b.resolution.1 (by positivity) (by positivity)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem profile :
    Profile b.net.area b.net.L (1/(b.net.S:ℝ)) (threshold u h) (slices u h) (terminal u h) := by
  have hu := b.one
  have hh := b.height
  have hm := (snap (one_le_pow₀ hu : 1≤ u^7)).1
  exact Profile.split b.tall hm b.cuts.2.2.2 b.broad_area b.net.hl (by positivity)
    b.first_aperture b.first_length b.first_fee b.last_aperture b.last_length

end Chart

end Extreme

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- LadderLogs2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Rider

namespace Extreme

open Crest
variable {D R t V u m l g h p j : ℝ} {M L : ℕ} {J : Finset Rider} {X : Rider}

variable {W : ℕ}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem sat_log {U W : ℕ} (hw : 2≤ W) (hh : U≤ W^2) :
    (Nat.log 2 U:ℝ)+1 ≤ 10*(1+Real.log W) := by
  have h2 : (1:ℝ)≤ W := by exact_mod_cast (by omega : 1≤ W)
  have h3 := Real.log_nonneg h2
  have h4 : 2/Real.log 2≤ 5 := by
    rw [div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)< 2))]
    linarith only [Real.log_two_gt_d9]
  refine (natLog_add_one_le (W^2) U (hw.trans (Nat.le_self_pow (by decide) _)) hh).trans ?_
  rw [Nat.cast_pow,Real.log_pow]
  norm_num
  exact (mul_le_mul_of_nonneg_right h4 (by positivity)).trans (by linarith only [h3])

namespace Chart
variable (b : Chart D R t V u m l g h M L)
include b


set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem room (hw : V≤ W) : 2≤ W := by
  have h2 : (2:ℝ)≤ W := by linarith only [b.big,hw]
  exact_mod_cast h2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem mesh : (b.net.W:ℝ)≤ V^2 := by
  have hl := b.length
  have hm := hl.trans b.order
  have hv := b.v
  have hs : b.net.W≤ 2*depthSteps V m l := by
    apply Nat.le_of_mul_le_mul_left _ hm
    refine b.patches.2.2.trans ?_
    rw [mul_comm M]
    exact Nat.mul_le_mul_left _ b.order
  have hz : (b.net.Z:ℝ)≤ 2*(10^7*(32768*V^2)) :=
    b.budget.2.trans (by gcongr;exact b.depth_upper)
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ (2*(depthSteps V m l:ℝ))^2 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hs) _
    _ = 4*(depthSteps V m l:ℝ)^2 := by ring
    _ ≤ 4*(4*(2*(10^7*(32768*V^2)))) := by
      refine mul_le_mul_of_nonneg_left (b.steps.2.trans (mul_le_mul_of_nonneg_left hz (by norm_num)))
        (by norm_num)
    _ = (4*4*2*10^7*32768)*V^2 := by ring
    _ ≤ V^2*V^2 := by
      have h : 4*4*2*10^7*32768≤ V := by linarith only [b.big]
      exact mul_le_mul_of_nonneg_right (h.trans (le_self_pow₀ hv (by decide))) (by positivity)
    _ = _ := by ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem log_cap (hw : V≤ W) : (terminal u h:ℝ)+1≤ 10*(1+Real.log W) := by
  have hu := b.one
  have hh := b.height
  have h0 : (1:ℝ)≤ W := b.v.trans hw
  refine sat_log (b.room hw) ?_
  have h1 := (((div_le_self (by positivity) hh : u^88/h ≤ u^88).trans
    (pow_le_pow_right₀ hu (by decide))).trans b.fit).trans hw
  have h2 := (Nat.floor_le (by positivity)).trans (h1.trans (le_self_pow₀ h0 (by decide : 2≠(0:ℕ))))
  exact_mod_cast h2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem expense (hw : V≤ W) :
    Bow.expense b.net.M b.net.W ≤ 10^114*(M:ℝ)^4*(1+Real.log W)^4 := by
  have hm : (1:ℝ)≤ M := b.net.hm
  have h1 : (1:ℝ)≤ W := b.v.trans hw
  have hv := b.v
  have hw' := b.room hw
  have h2 : M≤ W := by exact_mod_cast b.mupper.trans hw
  have h3 : b.net.W≤ W^2 := by exact_mod_cast b.mesh.trans (pow_le_pow_left₀ (by positivity) hw 2)
  have hn := Real.log_nonneg h1
  have hh := Real.log_nonneg hm
  have hs := sat_log hw' (Nat.pow_le_pow_left h2 2)
  have ht := sat_log hw' h3
  have h4 : ((Bow.shelf M b.net.W).card:ℝ)+1≤ 101*(1+Real.log W)^2 := by
    rw [Bow.shelf,card_product,card_range,card_range]
    push_cast
    refine (add_le_add_left (mul_le_mul hs ht (by positivity) (by positivity)) 1).trans ?_
    nlinarith only [hn,sq_nonneg (Real.log W)]
  have h5 := Real.log_le_log (by positivity) (b.mupper.trans hw)
  change Bow.expense M b.net.W≤_
  unfold Bow.expense
  calc
    _ ≤ 10^110*(M:ℝ)^4*(1+Real.log W)^2*(101*(1+Real.log W)^2) := by gcongr
    _ = (10^110*101)*(M:ℝ)^4*(1+Real.log W)^4 := by ring
    _ ≤ _ := by gcongr;norm_num

end Chart

end Extreme

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- LadderPrice -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Rider

namespace Extreme

open Crest
variable {D R t V u m l g h p j : ℝ} {M L : ℕ} {J : Finset Rider} {X : Rider}

variable {W : ℕ}
namespace Chart
variable (b : Chart D R t V u m l g h M L)
include b

variable (w : Weight m l g h p j)
include w


set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem tip : b.net.area^2*stepWidth (terminal u h) ≤ 8192*u^712*p := by
  have hu := b.one
  have hh := b.height
  have hp := w.prime
  have ha : 1≤ b.net.area := b.net.area_pos
  have hn := stepWidth_pos (terminal u h)
  calc
    _ ≤ (4*u^400*(m*l))^2*(32*h/u^88) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) b.surface _) b.resolution.2 hn.le (by positivity)
    _ = 512*u^712*((m*l)^2*h) := by field_simp;ring
    _ ≤ 512*u^712*(16*p) := mul_le_mul_of_nonneg_left w.quarter (by positivity)
    _ = _ := by ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem density : b.net.area^3/((slices u h:ℝ)*threshold u h^2) ≤ 4096*u^712*p := by
  have hu := b.one
  have hm := b.mpos
  have hl := b.lpos
  have hp := w.prime
  have hs := b.cuts.1
  have ha : 1≤ b.net.area := b.net.area_pos
  calc
    _ = b.net.area^3*(slices u h:ℝ)/u^570 := by unfold threshold;field_simp
    _ ≤ (4*u^400*(m*l))^3*u^22/u^570 := by gcongr;exact b.surface;exact b.small_slice
    _ = 64*u^652*((m*l)^3) := by field_simp;ring
    _ ≤ 64*u^712*(64*p) := by gcongr;norm_num;exact w.triple
    _ = _ := by ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem slices_cost : b.net.area^2/(slices u h:ℝ)^4 ≤ 4096*u^712*p := by
  have hu := b.one
  have hh := b.height
  have hp := w.prime
  have ha : 1≤ b.net.area := b.net.area_pos
  calc
    _ ≤ (4*u^400*(m*l))^2/(u^88/(16*h)) := by
      gcongr
      · exact b.surface
      · exact b.cut4.1
    _ = 256*u^712*((m*l)^2*h) := by field_simp;ring
    _ ≤ 256*u^712*(16*p) := mul_le_mul_of_nonneg_left w.quarter (by positivity)
    _ = _ := by ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem tilt (hw : V≤ W) :
    (slices u h:ℝ)*(4*Bow.expense b.net.M b.net.W/saving u g) ≤
    10^118*u^712*(1+Real.log W)^4*p := by
  have hu := b.one
  have hm := b.mpos
  have hg := b.expand
  have hp := w.prime
  have hs := b.gain
  have he : 0≤ Bow.expense b.net.M b.net.W := by unfold Bow.expense;positivity
  calc
    _ ≤ u^22*(4*(10^114*(2*u^200*m)^4*(1+Real.log W)^4)/saving u g) := by
      gcongr
      · exact b.small_slice
      · exact (b.expense hw).trans (by gcongr;exact b.mh)
    _ = 64*10^114*u^710*(1+Real.log W)^4*(m^4*g^2) := by unfold saving;field_simp;ring
    _ ≤ 64*10^114*u^712*(1+Real.log W)^4*(16*p) := by
      gcongr _ * ?_ * _ * ?_
      · exact pow_le_pow_right₀ hu (by decide)
      exact w.fourth
    _ = (64*10^114*16)*u^712*(1+Real.log W)^4*p := by ring
    _ ≤ _ := by gcongr;norm_num

set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem price (hw : V≤ W) :
    b.net.price (saving u g) (threshold u h) (slices u h) (terminal u h) ≤
    10^120*u^712*(1+Real.log W)^4*p := by
  have hu := b.one
  have hp := w.prime
  have hn := Real.log_nonneg (b.v.trans hw)
  have h1 : u^712*p ≤ u^712*(1+Real.log W)^4*p :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by linarith only [hn]))) (by positivity)
  unfold Loom.price
  linarith only [b.tip w,b.density w,b.slices_cost w,b.tilt w hw,h1,show 0≤ u^712*p by positivity]

end Chart

end Extreme

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- LadderRip2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Rider

namespace Extreme

open Crest
variable {D R t V u m l g h p j : ℝ} {M L : ℕ} {J : Finset Rider} {X : Rider}

variable {W : ℕ}
namespace Chart
variable (b : Chart D R t V u m l g h M L)
include b


set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem volume :
    b.net.area*b.net.Z*b.net.S*b.net.W ≤ 10^17*u^400*V^2*m^4*l^6 := by
  have hu := b.one
  have hm := b.mpos
  have hl := b.lpos
  have hv := b.v
  have h1 : (M:ℝ)*b.net.W ≤ 2*b.net.S*(L:ℝ) := by exact_mod_cast b.patches.2.2
  have h2 : (b.net.S:ℝ)^2≤ 4*b.net.Z := b.steps.2
  have h3 : (b.net.Z:ℝ)≤ 2*(10^7*(V*m^2*l^2)) := b.budget.2
  change ((M:ℝ)*L)*b.net.Z*b.net.S*b.net.W≤_
  calc
    _ = (M*b.net.W:ℝ)*(L*b.net.Z*b.net.S:ℝ) := by ring
    _ ≤ 2*b.net.S*(L:ℝ)*(L*b.net.Z*b.net.S:ℝ) := by gcongr
    _ = 2*(L:ℝ)^2*b.net.Z*(b.net.S:ℝ)^2 := by ring
    _ ≤ 2*(L:ℝ)^2*b.net.Z*(4*b.net.Z) := by gcongr
    _ = 8*(L:ℝ)^2*(b.net.Z:ℝ)^2 := by ring
    _ ≤ 8*(2*u^200*l)^2*(2*(10^7*(V*m^2*l^2)))^2 := by gcongr;exact b.lh
    _ = (128*10^14)*u^400*V^2*m^4*l^6 := by ring
    _ ≤ _ := by gcongr;norm_num

set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem rip (w : Weight m l g h p j) (hw : V≤ W) :
    b.net.rip (saving u g) (threshold u h) (slices u h) (terminal u h) ≤
      (10^132*10^133)*(1+Real.log W)^9*u^1112*V^2*m^4*l^6*p := by
  have hu := b.one
  have hh := b.height
  have hl := b.lpos
  have hm := b.mpos
  have hp := w.prime
  have hv := b.v
  have hn := Real.log_nonneg (hv.trans hw)
  have ha : 1≤ b.net.area := b.net.area_pos
  have hh1 := b.net.price_nn b.gain.le (threshold u h) (slices u h) (terminal u h)
  let r := b.net.price (saving u g) (threshold u h) (slices u h) (terminal u h)
  have hr : 0≤ r := hh1
  calc
    _ = 10^120*((terminal u h:ℝ)+1)^5*(b.net.area*b.net.Z*b.net.S*b.net.W)*r := by
      unfold Loom.rip r;ring
    _ ≤ 10^120*(10*(1+Real.log W))^5*(10^17*u^400*V^2*m^4*l^6)*
        (10^120*u^712*(1+Real.log W)^4*p) := by
      gcongr _ * ?_^5 * ?_ * ?_
      · exact b.log_cap hw
      · exact b.volume
      · exact b.price w hw
    _ = (10^131*10^131)*(1+Real.log W)^9*u^1112*V^2*m^4*l^6*p := by generalize 1+Real.log W = Y;ring
    _ ≤ _ := by gcongr <;> norm_num

set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem width : V*m*l^3/(4*32768) ≤ waist b.net (baseDepth V m l) := by
  have hu := b.one
  have hm := b.mpos
  have hl := b.lpos
  have hv := b.v
  have hM : (1:ℝ)≤ M := b.net.hm
  change _≤(V*m^2*l^2/32768)*L/M
  calc
    _ = (V*m^2*l^2/32768)*(u^200*l/2)/(2*u^200*m) := by field_simp;norm_num
    _ ≤ _ := by gcongr;exact b.ll;exact b.mh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem bill :
    invoice b.net D R (baseDepth V m l) (aliasGain D V u g) ≤
      132*V^2/m^2 + 10^44*V^2*u^28*g/(m^4*l^2)+10^24*V^2/(m^6*l^6) := by
  have hu := b.one
  have hm := b.mpos
  have hl := b.lpos
  have hg := b.expand
  have hv := b.v
  have hd := b.base
  have he : D*R^2=V^2/m^2 := (eq_div_iff (by positivity)).mpr b.square
  unfold invoice
  refine add_le_add (add_le_add (le_of_eq ?_) ?_) ?_
  · rw [mul_assoc (132:ℝ),he,mul_div_assoc]
  · calc
      _ = (2*10^36*128*32768)*V^2*u^28*g/(m^4*l^2) := by
        rw [mul_assoc (2*10^36:ℝ) D (R^2),he]
        unfold buck baseDepth weight aliasGain
        field_simp
      _ ≤ _ := by gcongr;norm_num
  · calc
      _ ≤ 7500000*D^2*(256*R^2/(V*m*l^3/(4*32768)))^2 := by
        unfold race
        have h1 := (by positivity : 0< V*m*l^3/(4*32768)).trans_le b.width
        gcongr
        exact b.width
      _ = (7500000*256^2*(4*32768)^2)*(D*R^2)^2/(V^2*m^2*l^6) := by field_simp
      _ = (7500000*256^2*(4*32768)^2)*V^2/(m^6*l^6) := by rw [he];field_simp
      _ ≤ _ := by gcongr;norm_num

end Chart

end Extreme

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- LadderLevy2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Rider

namespace Extreme

open Crest
variable {D R t V u m l g h p j : ℝ} {M L : ℕ} {J : Finset Rider} {X : Rider}

variable {W k : ℕ} {Q σ : ℤ}

def target (W : ℕ) (V u : ℝ) := 10^90*(1+Real.log W)^3*(V^2*u^285)
def tax (W k : ℕ) :=
  10^91*(1+Real.log W)^3*Real.exp 168*(cropRate (border W))^(k+2)+10^22

set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem Core.paid (c : Core D t V u) (hw : V≤ W) : 0≤ target W V u := by
  have hu := c.one
  have hn := Real.log_nonneg (c.v.trans hw)
  unfold target;positivity

set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem tax_one (hw : 1≤ W) : 1≤ tax W k := by
  have hc := cropRate_one (border W)
  have hn := Real.log_nonneg (by exact_mod_cast hw : (1:ℝ)≤ W)
  unfold tax
  exact le_add_of_nonneg_of_le (by positivity) (by norm_num)

namespace Chart
variable (b : Chart D R t V u m l g h M L)
include b

variable (w : Weight m l g h p j)
include w

set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem discount :
    invoice b.net D R (baseDepth V m l) (aliasGain D V u g) * (m^4*l^6*p) ≤
      10^48*V^2*u^28*j^2 := by
  have hu := b.one
  have hm := b.mpos
  have hl := b.lpos
  have hp := w.prime
  calc
    _ ≤ (132*V^2/m^2 + 10^44*V^2*u^28*g/(m^4*l^2)+10^24*V^2/(m^6*l^6)) * (m^4*l^6*p) :=
      mul_le_mul_of_nonneg_right b.bill (by positivity)
    _ = 132*V^2*(p*m^2*l^6) + 10^44*V^2*u^28*(p*g*l^4)+10^24*V^2*(p/m^2) := by
      field_simp
    _ ≤ 132*V^2*(256*j^2) + 10^44*V^2*u^28*(16*j^2)+10^24*V^2*(4*j^2) := by
      gcongr _ * ?_ + _ * ?_ + _ * ?_
      · exact w.light
      · exact w.spin
      · rw [div_le_iff₀ (by positivity)]
        exact w.broad.trans_eq (by ring)
    _ ≤ _ := by
      have hh := le_mul_of_one_le_right (show 0≤ V^2*j^2 by positivity)
        (one_le_pow₀ hu : 1≤ u^28)
      linarith only [hh,show 0≤ V^2*j^2 by positivity]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem cost_four (hw : V≤ W) (hc : (J.card:ℝ)≤ 3000*V^2/j) :
    (J.card:ℝ)^2 * invoice b.net D R (baseDepth V m l) (aliasGain D V u g) *
      b.net.rip (saving u g) (threshold u h) (slices u h) (terminal u h) ≤
      (target W V u)^4 := by
  have hu := b.one
  have hd := b.base
  have hg := b.expand
  have hv := b.v
  have hp := w.prime
  have hj := w.card
  have hn := Real.log_nonneg (hv.trans hw)
  have he : 0 ≤ invoice b.net D R (baseDepth V m l) (aliasGain D V u g) := by
    unfold invoice buck baseDepth weight aliasGain;positivity
  let F := invoice b.net D R (baseDepth V m l) (aliasGain D V u g)
  let Y := 1+Real.log W
  have hy : 1≤ Y := by unfold Y;linarith only [hn]
  have h1 : F*(m^4*l^6*p) ≤ 10^48*V^2*u^28*j^2 := b.discount w
  calc
    _ ≤ (J.card:ℝ)^2*F*((10^132*10^133)*Y^9*u^1112*V^2*m^4*l^6*p) :=
      mul_le_mul_of_nonneg_left (b.rip w hw) (mul_nonneg (sq_nonneg _) he)
    _ = (J.card:ℝ)^2*((10^132*10^133)*Y^9*u^1112*V^2)*(F*(m^4*l^6*p)) := by ring
    _ ≤ (3000*V^2/j)^2*((10^132*10^133)*Y^9*u^1112*V^2)*(10^48*V^2*u^28*j^2) := by
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hc _) (by positivity)) (by positivity))
    _ = (3000^2*(10^156*10^157))*Y^9*V^8*u^1140 := by field_simp
    _ ≤ (10^40*(10^160*10^160))*Y^12*V^8*u^1140 := by gcongr <;> norm_num
    _ = _ := by change _=(10^90*Y^3*(V^2*u^285))^4;ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem due (hw : V≤ W) (hc : (J.card:ℝ)≤ 3000*V^2/j) :
    Loom.bill J (threshold u h) (slices u h) (terminal u h) (target W V u) ≤
    10^91*(1+Real.log W)^3*(V^2*(u^200)^2/u^115) := by
  have hu := b.one
  have hv := b.v
  have hj := w.card
  have hn := Real.log_nonneg (hv.trans hw)
  have ha := b.tall
  have h1 := hc.trans (div_le_self (by positivity) hj)
  have ht : (terminal u h:ℝ)+1≤ 10*(1+Real.log W)^3 :=
    (b.log_cap hw).trans (by gcongr;exact le_self_pow₀ (by linarith only [hn]) (by decide))
  have hr : V^2*(u^200)^2/u^115=V^2*u^285 := by field_simp
  rw [hr,Loom.bill,Loom.level,Crest.height,liftCost,mul_assoc (16:ℝ),b.meter]
  unfold target
  calc
    _ ≤ 3000*V^2*(1025*(16*u^285*(4*(10*(1+Real.log W)^3))))+
        10^90*(1+Real.log W)^3*(V^2*u^285) := by gcongr
    _ = (3000*1025*16*4*10+10^90)*(1+Real.log W)^3*(V^2*u^285) := by ring
    _ ≤ _ := by gcongr;norm_num

set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem mass (hc : (J.card:ℝ)≤ 3000*V^2/j) :
    (J.card:ℝ)*(9*(M:ℝ)*L)*(10^15/u^115) ≤ 10^22*(V^2*(u^200)^2/u^115) := by
  have hu := b.one
  have hj := w.card
  have hl := b.lpos
  have hm := b.mpos
  have h1 : (M:ℝ)*L≤ 4*u^400*(4*j) :=
    b.surface.trans (mul_le_mul_of_nonneg_left w.full (by positivity))
  rw [mul_assoc (9:ℝ)]
  calc
    _ ≤ 3000*V^2/j*(9*(4*u^400*(4*j)))*(10^15/u^115) := by gcongr
    _ = (3000*9*4*4*10^15)*(V^2*(u^200)^2/u^115) := by field_simp
    _ ≤ _ := by gcongr;norm_num

end Chart

end Extreme

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- LadderMeter -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Rider

namespace Extreme

open Crest
variable {D R t V u m l g h p j : ℝ} {M L : ℕ} {J : Finset Rider} {X : Rider}

variable {W k : ℕ} {Q σ : ℤ}

structure Meter (D R t V u : ℝ) (J : Finset Rider) (W M L : ℕ) : Prop where
  fleet : Fleet D R J
  small : R≤ W
  slim : D≤ W
  wide : V≤ W
  form : ∃ m l g h p j : ℝ, Chart D R t V u m l g h M L ∧ Weight m l g h p j ∧
    (J.card:ℝ)≤ 3000*V^2/j

set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem Meter.trace (c : Meter D R t V u J W M L)
    (hs : |σ|=1) (hq : ∀ X ∈ J,Ready Q σ X) (hQ : Q≤ W)
    {Aperture : Rider → Ray → Prop} (a : ℝ)
    (hclip : ∀ {ξ : Rider → ℕ} {f : Rider → Ray → ℂ} {B : ℝ},
      Crate Q σ W J (carriage M L) → Ribbon J (carriage M L) ξ f B → 0≤ B →
      Ribbon J (carriage M L) ξ (clipRay Aperture f) (B*(cropRate (border W))^(k+2))) :
    traceL J (carriage M L) (clipRay Aperture (Rider.mirror t a σ)) ≤
      tax W k*(V^2*(u^200)^2/u^115) := by
  obtain ⟨m,l,g,h,p,j,b,w,hc⟩ := c.form
  have hu := b.one
  have hr := b.radius
  have hd : 0< D := zero_lt_one.trans_le b.base
  have hl := Real.log_nonneg (b.v.trans c.wide)
  have hb := b.paid c.wide
  have hf := b.scope c.fleet hs hq
  have box (x : Ray) (hx : x ∈ carriage M L) : b.net.Box x := carriage_mem.mp hx
  have hmain := hf.ribbon a box b.zoom b.profile hb (b.cost_four w c.wide hc)
  have htop := hmain.mono (mul_le_mul_of_nonneg_right (b.due w c.wide hc) (Real.exp_pos 168).le)
  have hcrate := fleet_crate c.fleet hr c.small c.slim hQ hq
    (b.mupper.trans (c.wide.trans (by linarith only [Nat.cast_nonneg (α:=ℝ) W] : (W:ℝ)≤ 2*W))) (L:=L)
  have htr := (hclip hcrate htop (by positivity)).take_trace
  have herr (X : Rider) (hx : X ∈ J) (x : Ray) (hy : x ∈ carriage M L) :
      ‖Rider.mirror t a σ X x-reflected t a M L σ X x‖ ≤ 10^15/u^115 := by
    have hy' := c.fleet.mark X hx
    have hq2 : 2≤ X.q := by exact_mod_cast hr.trans hy'.qlo
    have hb' : 0< X.b := by exact_mod_cast hy'.bpos (by linarith only [hr]) hd
    exact ((hq X hx).pulse hq2 hb' (box x hy) b.time.le (-a*(lift σ X x).1)).trans (b.tail hy')
  have hm : (J.card:ℝ)*(carriage M L).card*(10^15/u^115) ≤ 10^22*(V^2*(u^200)^2/u^115) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (carriage_card b.length (b.length.trans b.order)) (by positivity)) (by positivity)).trans
      (b.mass w hc)
  exact (packet_error herr (by positivity)).trans
    ((add_le_add htr hm).trans_eq (by unfold tax;ring))

variable {P : Finset Ray} {H : ℝ} {i j₀ r : ℕ}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem short_fee (g : Trail Q D H P) (hi : (σ,j₀) ∈ P.image (index Q))
    (hp : Polygon P W r k) (hH : H≤ W) (hL : L≤ span H Q)
    (h : Meter D (shell j₀) t V u (team Q P σ j₀) W (span H (shell j₀)) L)
    (a : ℝ) :
    ‖∑ p ∈ shortPart Q σ P j₀ L,tone t a p‖ ≤ tax W (k+1)*(V^2*(u^200)^2/u^115) := by
  obtain ⟨_,_,_,_,_,_,b,_,_⟩ := h.form
  have hm := folded_trace _ _ _ σ t a (g.short_total b.length hL σ j₀)
  refine hm.trans (h.trace (g.bounds hi).1 (fun _ hx => (g.group hx).1)
    (by exact_mod_cast g.hH.trans hH) a ?_)
  intro ξ f B hc hh hb
  have hr := cropRate_one (border W)
  exact (hc.curtain hp hh hb).mono (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by omega)) hb)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 720000 in
theorem new_fee (g : Trail Q D H P) (hi : (σ,j₀) ∈ P.image (index Q))
    (hp : Polygon P W r k) (hH : H≤ W) (hL : 1≤ L) (hL' : L≤ 2*W)
    (h : Meter D (shell i) t V u (newTeam Q σ P j₀ L i) W
      (span H (shell i)) (span H (shell i))) (a : ℝ) :
    ‖∑ p ∈ classPart Q σ P j₀ L i,tone t a p‖ ≤ tax W (k+1)*(V^2*(u^200)^2/u^115) := by
  have hm := folded_trace _ _ _ (-σ) t a (g.new_total hL σ j₀ i)
  refine hm.trans (h.trace (by rw [abs_neg,(g.bounds hi).1])
    (fun _ hx => (g.new_group hL hx).1) (by exact_mod_cast (Int.floor_le H).trans hH) a ?_)
  intro ξ f B hc hh hb
  exact hc.next_curtain hp hL' Q hh hb


end Extreme

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
