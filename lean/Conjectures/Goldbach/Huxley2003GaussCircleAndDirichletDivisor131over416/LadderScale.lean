import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.LadderBudget

/-!
Complete packet pointwise estimate, with short and switched frames, and
its scale selection at T = N^(1/832). At low heights or low total phase
use the fourth-derivative descent on the dual side. On the remaining
shells take V = Q sqrt(D), u^200 = H/Q, and x^5 = H N/a. The inequalities
u^570 ≤ V, D ≤ V u^120 and sqrt(HN/a) ≤ 2 T^262 u^115
hold simultaneously, including both floor/ceiling endpoints.
-/

/- LadderOld2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Rider

namespace Extreme

open scoped Classical
variable {Q σ : ℤ} {L j i W r k M C Z : ℕ} {X Y : Rider} {p x y : Ray} {P S : Finset Ray}
  {D H R T t a E F B : ℝ} {J : Finset Rider}
variable {V u w ρ R' : ℝ}



structure Rig (Q : ℤ) (D H t V u : ℝ) : Prop extends Core D t V u where
  q : 16≤ Q
  width : H=Q*u^200
  square : D*(Q:ℝ)^2=V^2

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem Core.size (c : Core D t V u) : 1≤ u^115 := one_le_pow₀ c.one
set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem Core.unit_height (c : Core D t V u) : 1≤ u^200 := one_le_pow₀ c.one
set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem Core.gu (c : Core D t V u) : u^115≤ u^200 := pow_le_pow_right₀ c.one (by decide)

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem Rig.gq (h : Rig Q D H t V u) : u^115≤ Q := by
  have hy := h.v
  have hu := h.one
  have hd := h.base
  have hq : (0:ℝ)< Q := by exact_mod_cast (show 0< Q by linarith only [h.q])
  apply le_of_sq_le_sq _ hq.le
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hd)
  calc
    _ ≤ V*u^120*(u^115)^2 := by gcongr;exact h.broad
    _ = V*u^350 := by ring
    _ ≤ V*V := by gcongr;exact (pow_le_pow_right₀ hu (by decide)).trans h.fit
    _ = _ := by rw [h.square,sq]

structure Keel (Q : ℤ) (D H R t V u w : ℝ) : Prop extends Rig Q D H t V u where
  radius : 2≤ R
  w1 : 1≤ w
  trim : w^2≤ u^115
  side : R*w^2=Q

namespace Keel

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem rpos (h : Keel Q D H R t V u w) : 0< R := by linarith [h.radius]
set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem qpos (h : Keel Q D H R t V u w) : (0:ℝ)< Q := by
  exact_mod_cast (show 0< Q by linarith [h.q])
set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem wpos (h : Keel Q D H R t V u w) : 0< w := zero_lt_one.trans_le h.w1

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem order (h : Keel Q D H R t V u w) : R≤ Q ∧ (Q:ℝ)≤ H := by
  have hq : R≤ Q := (le_mul_of_one_le_right h.rpos.le (one_le_pow₀ h.w1)).trans_eq h.side
  exact ⟨hq,by rw [h.width];exact le_mul_of_one_le_right h.qpos.le h.unit_height⟩

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem bridge (h : Keel Q D H R t V u w) :
    1≤ plank (u^200) w ∧ plank (u^200) w≤ span H Q ∧ (u^200)/w/2≤ plank (u^200) w ∧ (plank (u^200) w:ℝ)≤(u^200)/w ∧
    (u^200)/w < plank (u^200) w+1 := by
  have hw := h.wpos
  have hu := h.unit_height
  have hq := h.qpos
  have hw1 := h.w1
  have h1 : w≤(u^200) := (le_self_pow₀ hw1 (by decide : 2≠(0:ℕ))).trans (h.trim.trans h.gu)
  have h2 : 1≤(u^200)/w := (one_le_div hw).mpr h1
  have h3 : 1≤ plank (u^200) w := Nat.le_floor (by simpa using h2)
  have h4 : (plank (u^200) w:ℝ) ≤ (u^200)/w := Nat.floor_le (by positivity)
  have h5 : (u^200)/w < plank (u^200) w+1 := Nat.lt_floor_add_one _
  have h6 : (1:ℝ)≤ plank (u^200) w := by exact_mod_cast h3
  have h7 : (u^200)/w≤ H/Q := by
    rw [h.width,mul_comm (Q:ℝ) (u^200),mul_div_cancel_right₀ _ hq.ne']
    exact div_le_self (by positivity) hw1
  refine ⟨h3,?_,by linarith,h4,h5⟩
  exact_mod_cast h4.trans (h7.trans (span_range hq h.order.2).2.1)


set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem cap (h : Keel Q D H R t V u w) : 4*w≤ u^59 := by
  have hu := h.one
  have h3 : (4:ℝ)^2 ≤ u^3 := (by norm_num : (4:ℝ)^2≤ 10^3).trans
    (pow_le_pow_left₀ (by norm_num) h.thick _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (mul_le_mul h3 h.trim (by positivity) (by positivity)).trans_eq (by ring)

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem chart (h : Keel Q D H R t V u w) :
    Chart D R t V u (w^2) (1/w) w 1 (span H R) (plank (u^200) w) := by
  have hr := h.rpos
  have hw := h.wpos
  have hu := h.unit_height
  have hw1 := h.w1
  obtain ⟨_,hm,hm'⟩ := span_range hr (h.order.1.trans h.order.2)
  obtain ⟨_,hlt,hl,hl',_⟩ := h.bridge
  have he : H/R=u^200*w^2 := by rw [h.width,←h.side];field_simp
  have he' : 2*H/R=2*u^200*w^2 := by rw [mul_div_assoc,he,mul_assoc]
  have hb := div_le_self (show (0:ℝ)≤ 1 by norm_num) hw1
  refine ⟨h.toCore,h.radius,?_,hw1,by linarith only [h.cap,hw],le_rfl,hw1,
    hb.trans (one_le_pow₀ hw1),le_rfl,?_,by linarith only [hb],?_,
    he.ge.trans hm,hm'.trans he'.le,by rwa [←div_eq_mul_one_div],?_,
    hlt.trans (span_order hr h.order.1 (h.qpos.trans_le h.order.2))⟩
  · rw [mul_assoc,←mul_pow,h.side,h.square]
  · linarith only [sq_nonneg w]
  · rw [show w^2*(1/w)=w by field_simp]
    simpa using hw1
  rw [←div_eq_mul_one_div]
  exact hl'.trans (div_le_div_of_nonneg_right (by linarith only [hu]) hw.le)

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem pay (h : Keel Q D H R t V u w) (hj : Fleet D R J)
    (hv : V≤ W) (hh : H≤ W) (hd : D≤ W) :
    Meter D R t V u J W (span H R) (plank (u^200) w) := by
  have hw := h.wpos
  have hw1 := h.w1
  have he : D*R^2=V^2/w^4 := (eq_div_iff (by positivity)).mpr (by
    rw [show w^4=(w^2)^2 by ring];exact h.chart.square)
  refine ⟨hj,(h.order.1.trans h.order.2).trans hh,hd,hv,
    w^2,1/w,w,1,w^10,w^4,h.chart,?_,?_⟩
  · have h1 : w^2*(1/w)=w := by field_simp
    constructor
    · exact one_le_pow₀ hw1
    · exact one_le_pow₀ hw1
    · rw [h1];linarith only [le_self_pow₀ hw1 (by decide : (4:ℕ)≠0),hw]
    · rw [h1,mul_one];linarith only [pow_le_pow_right₀ hw1 (by decide : (2:ℕ)≤ 10),sq_nonneg w]
    · rw [h1];linarith only [pow_le_pow_right₀ hw1 (by decide : (3:ℕ)≤ 10),
        one_le_pow₀ hw1 (n:=3)]
    · rw [show (w^2)^4*w^2=w^10 by ring];linarith only [show 0≤ w^10 by positivity]
    · field_simp;norm_num
    · field_simp;linarith only [hw1]
    · field_simp;linarith only [one_le_pow₀ hw1 (n:=2)]
  refine hj.card.trans ?_
  rw [mul_assoc,he,←mul_div_assoc]
  gcongr;norm_num
end Keel

end Extreme

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- LadderNew -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Rider

namespace Extreme

open scoped Classical
variable {Q σ : ℤ} {L j i W r k M C Z : ℕ} {X Y : Rider} {p x y : Ray} {P S : Finset Ray}
  {D H R T t a E F B : ℝ} {J : Finset Rider}
variable {V u w ρ R' : ℝ}


structure Foil (D H R t V u ρ : ℝ) : Prop extends Core D t V u where
  radius : 2≤ R
  lo : 1≤ ρ
  height : R≤ H
  square : D*R^2=V^2*ρ^2/4
  width : H/R=(u^200)*(2/ρ)
  range : ρ≤ u^59

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem Keel.foil (h : Keel Q D H R t V u w) (hr : (Q:ℝ)≤ 2*R') (hr' : R'≤ H)
    (hside : R'*(plank (u^200) w+1)≤ 2*H) (hj : (J.card:ℝ)≤ 264*D*R*R') :
    Foil D H R' t V u (2*R'/Q) ∧ (J.card:ℝ)≤ 2112*V^2/(2*R'/Q) := by
  have hq : (16:ℝ)≤ Q := by exact_mod_cast h.q
  have hq0 := h.qpos
  have hr0 : 0< R' := by linarith
  have hu := h.unit_height
  have hw := h.wpos
  have hv := h.v
  have hg := h.size
  have hd := h.base
  have hR := h.rpos
  have h1 : 2*R'/Q≤ 4*w := by
    have h2 : R'*((u^200)/w)≤ 2*H :=
      (mul_le_mul_of_nonneg_left h.bridge.2.2.2.2.le hr0.le).trans hside
    rw [h.width,←mul_div_assoc,div_le_iff₀ hw] at h2
    rw [div_le_iff₀ hq0]
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hu);linarith
  have h3 : R'≤ 2*w*Q := by linarith [(div_le_iff₀ hq0).mp h1]
  refine ⟨⟨h.toCore,by linarith,(one_le_div hq0).mpr hr,hr',?_,?_,?_⟩,?_⟩
  · rw [←h.square];field_simp;norm_num
  · rw [h.width];field_simp
  · exact h1.trans h.cap
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ 264*D*R*(2*w*Q)*(2*(2*w*Q)/Q) := by gcongr;exact hj.trans (by gcongr)
    _ = 2112*(D*(R*w^2)*Q) := by field_simp;ring
    _ = 2112*V^2 := by rw [h.side,←h.square];ring

namespace Foil

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem chart (h : Foil D H R t V u ρ) :
    Chart D R t V u (2/ρ) (2/ρ) ρ ρ (span H R) (span H R) := by
  have hr : 0< R := by linarith only [h.radius]
  have hu := h.unit_height
  have hρ := h.lo
  have hρ0 := zero_lt_one.trans_le hρ
  have hs : 1/ρ≤ 2/ρ := by gcongr;norm_num
  have h2 : 2/ρ≤ 2 := div_le_self (by norm_num) hρ
  obtain ⟨_,hm,hm'⟩ := span_range hr h.height
  rw [h.width] at hm
  rw [mul_div_assoc,h.width,←mul_assoc] at hm'
  refine ⟨h.toCore,h.radius,?_,hρ,h.range,hρ,le_rfl,hs,hs,
      h2.trans (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hρ)),h2,?_,hm,hm',
      (div_le_self (by positivity) (by norm_num)).trans hm,hm',le_rfl⟩
  · rw [h.square];field_simp;norm_num
  field_simp;norm_num

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem pay (h : Foil D H R t V u ρ) (hj : Fleet D R J)
    (hJ : (J.card:ℝ)≤ 2112*V^2/ρ) (hv : V≤ W) (hh : H≤ W) (hd : D≤ W) :
    Meter D R t V u J W (span H R) (span H R) := by
  have hρ := h.lo
  have h1 := one_le_pow₀ hρ (n:=2)
  have h2 := one_le_pow₀ hρ (n:=3)
  have h3 := one_le_pow₀ hρ (n:=5)
  have h4 := one_le_pow₀ hρ (n:=6)
  have h5 := one_le_pow₀ hρ (n:=10)
  refine ⟨hj,h.height.trans hh,hd,hv,2/ρ,2/ρ,ρ,ρ,1,ρ,h.chart,?_,hJ.trans ?_⟩
  · constructor
    · exact le_rfl
    · exact hρ
    all_goals field_simp;linarith only [h1,h2,h3,h4,h5]
  gcongr;norm_num
end Foil

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem tax_le (W k : ℕ) (hw : (1:ℝ)≤ W) : 4752≤ tax W k := by
  have hn := Real.log_nonneg hw
  have hc := cropRate_one (border W)
  unfold tax
  exact le_add_of_nonneg_of_le (by positivity) (by norm_num)

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem switch_slab (g : Trail Q D H P) (hi : (σ,j) ∈ P.image (index Q))
    (h : Keel Q D H (shell j) t V u w) (hp : Polygon P W r k)
    (hv : V≤ W) (hh : H≤ W) (hdr : D≤ W) (a : ℝ) :
    ‖∑ p ∈ route Q P σ j,tone t a p‖ ≤ ((W.log2:ℝ)+2)*(tax W (k+1)*(V^2*(u^200)^2/(u^115))) := by
  have hg := h.size
  have hd := tax_le W (k+1) (h.v.trans hv)
  have hd0 : 0< tax W (k+1) := by linarith
  obtain ⟨hL,hL',_,_,_⟩ := h.bridge
  have hL2 : plank (u^200) w≤ 2*W := by
    have h1 : (1:ℝ)≤ Q := by exact_mod_cast g.Qpos
    exact hL'.trans (by exact_mod_cast span_cap h1 hh g.Hpos)
  refine g.split_total hL hh (by positivity)
    (short_fee g hi hp hh hL' (h.pay (g.fleet σ j) hv hh hdr) a) ?_
  intro i hidx
  obtain ⟨p,hp',rfl⟩ := mem_image.mp hidx
  have hc := g.landed hL (mem_filter.mpr ⟨hp',rfl⟩ :
    p ∈ classPart Q σ P j (plank (u^200) w) (nextIndex Q σ p))
  have hh1 := hc.mark.qlo.trans (Int.le_floor.mp hc.ready.small)
  have hh2 : (Q:ℝ)≤ 2*shell (nextIndex Q σ p) :=
    (by exact_mod_cast hc.lead.le : (Q:ℝ)≤(nextRider Q σ p).q).trans hc.mark.qhi
  have hh3 := (mul_le_mul_of_nonneg_right hc.mark.qlo
    (by positivity : 0≤(plank (u^200) w:ℝ)+1)).trans hc.crown
  obtain ⟨hfoil,hJ⟩ := h.foil hh2 hh1 hh3 (g.new_card hL σ j _)
  exact new_fee g hi hp hh hL hL2 (hfoil.pay (g.new_fleet hL σ j _) hJ hv hh hdr) a

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem switch_shell (g : Trail Q D H P) (hi : (σ,j) ∈ P.image (index Q))
    (h : Rig Q D H t V u) (hp : Polygon P W r k)
    (hv : V≤ W) (hh : H≤ W) (hdr : D≤ W) (a : ℝ) :
    ‖∑ p ∈ route Q P σ j,tone t a p‖ ≤ ((W.log2:ℝ)+2)*(tax W (k+1)*(V^2*(u^200)^2/(u^115))) := by
  have hg := h.size
  have hd := tax_le W (k+1) (h.v.trans hv)
  have hd0 : 0< tax W (k+1) := by linarith
  have hq : (0:ℝ)< Q := by exact_mod_cast (show 0< Q from g.Qpos)
  have h0 := g.Hpos
  have hr := shell_pos j
  have hr' := (g.bounds hi).2
  have hd' := g.hD
  by_cases hsmall : (u^115)*shell j≤ Q
  · refine (g.loose hi t a).trans ?_
    have hm := (span_range hr (hr'.trans g.hH)).2.2
    have hl := (span_range hq g.hH).2.2
    have he : D*H^2=V^2*(u^200)^2 := by rw [h.width,mul_pow,←mul_assoc,h.square]
    calc
      _ ≤ 1188*D*(shell j)^2*(2*H/shell j)*(2*H/Q) := by gcongr
      _ = 4752*(D*H^2)*shell j/Q := by field_simp;ring
      _ ≤ 4752*(D*H^2/(u^115)) := by
        rw [div_le_iff₀ hq,mul_div_assoc',div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
        exact (by ring : 4752*(D*H^2)*shell j*(u^115)=4752*(D*H^2)*((u^115)*shell j)).le.trans (by gcongr)
      _ ≤ _ := by
        rw [he]
        exact (mul_le_mul_of_nonneg_right hd (by positivity)).trans
          (le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) W.log2]))
  let w := Real.sqrt ((Q:ℝ)/shell j)
  have hw : 1≤ w := Real.one_le_sqrt.mpr ((one_le_div hr).mpr hr')
  have hw2 : w^2=(Q:ℝ)/shell j := Real.sq_sqrt (by positivity)
  have hr2 : 2≤ shell j := by
    by_cases hj : j=0
    · exact False.elim (hsmall (by simpa [hj,shell] using h.gq))
    exact le_self_pow₀ (by norm_num) hj
  have hk : Keel Q D H (shell j) t V u w :=
    ⟨h,hr2,hw,hw2.le.trans ((div_le_iff₀ hr).mpr (not_le.mp hsmall).le),
      by rw [hw2];field_simp⟩
  exact switch_slab g hi hk hp hv hh hdr a

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem switch_packet (g : Trail Q D H P) (h : Rig Q D H t V u)
    (hp : Polygon P W r k) (hv : V≤ W) (hh : H≤ W) (hdr : D≤ W) (a : ℝ) :
    ‖∑ p ∈ P,tone t a p‖ ≤
      2*((Q.toNat.log2:ℝ)+1)*((W.log2:ℝ)+2)*tax W (k+1)*(D*H^2/(u^115)) := by
  have hg := h.size
  have hd := tax_le W (k+1) (h.v.trans hv)
  have hd0 : 0< tax W (k+1) := by linarith
  have he : D*H^2=V^2*(u^200)^2 := by rw [h.width,mul_pow,←mul_assoc,h.square]
  rw [he,mul_assoc (2*_ * _),mul_assoc (2*_) ]
  exact g.total (by positivity) (fun σ j hi => switch_shell g hi h hp hv hh hdr a)


end Extreme

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- LadderFlank2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Rider

namespace Extreme


def slat (N : ℕ) := (N:ℝ)^((1:ℝ)/832)
def notch (N : ℕ) := (slat N)^262

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem slat_props {N : ℕ} (hN : 2≤ N) :
    1≤ slat N ∧ 1≤ U N ∧ U N≤ notch N ∧
    (slat N)^832=N ∧ (slat N)^416=Real.sqrt N ∧
    (slat N)^334 ≤ (N:ℝ)^((167:ℝ)/416) ∧
    U N ≤ (slat N)^262 ∧ notch N=(N:ℝ)^((131:ℝ)/416) := by
  have hx : (0:ℝ)< N := by positivity
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  unfold notch slat U
  refine ⟨Real.one_le_rpow h1 (by norm_num),Real.one_le_rpow h1 (by norm_num),?_,?_,?_,?_,?_,?_⟩
  · rw [←Real.rpow_mul_natCast hx.le];exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  · rw [←Real.rpow_mul_natCast hx.le]; norm_num
  · rw [←Real.rpow_mul_natCast hx.le,Real.sqrt_eq_rpow];norm_num
  · rw [←Real.rpow_mul_natCast hx.le];exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  · rw [←Real.rpow_mul_natCast hx.le];exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  · rw [←Real.rpow_mul_natCast hx.le];norm_num


set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem flank_limits {a R T Q : ℝ} (ht : 1≤ T) (hq : 1≤ Q) (hqt : Q≤ T^23)
    (ha : T^334≤ a) (hcap : a≤ T^416) (ha' : a*Q^2≤ 2*T^393) (har : R*a=T^524*Q^2) :
    Q^4≤ R ∧ a*Q^14≤ 16*R^3 ∧ R*Q^4≤ a := by
  have ht0 := zero_lt_one.trans_le ht
  have hq0 := zero_lt_one.trans_le hq
  have ha0 : 0< a := lt_of_lt_of_le (by positivity) ha
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ ha0
    rw [har]
    calc
      _ = a*Q^2*Q^2 := by ring
      _ ≤ T^416*(T^23)^2*Q^2 := by gcongr
      _ = T^462*Q^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (by decide : 462≤(524:ℕ))) (sq_nonneg Q)
  · apply le_of_mul_le_mul_right _ (by positivity : 0< a^3)
    calc
      _ = (a*Q^2)^4*Q^6 := by ring
      _ ≤ (2*T^393)^4*Q^6 := by gcongr
      _ = 16*(T^524*Q^2)^3 := by ring
      _ = _ := by rw [←har];ring
  · apply le_of_mul_le_mul_right _ ha0
    calc
      _ = R*a*Q^4 := by ring
      _ = T^524*Q^6 := by rw [har];ring
      _ ≤ T^524*(T^23)^6 := by gcongr
      _ = T^662 := by ring
      _ ≤ T^668 := pow_le_pow_right₀ ht (by decide)
      _ = T^334*T^334 := by ring
      _ ≤ _ := by gcongr

set_option maxRecDepth 12500 in
set_option maxHeartbeats 500000 in
theorem flank_root_front {l r : ℕ} {w T R a Q : ℝ}
    (hl : 1 ≤ l) (hlr : l ≤ r) (hw : 0 ≤ w)
    (h1 : R/8 ≤ (l:ℝ)+w) (h2 : (r:ℝ)+w ≤ 2*R) (hR : 16 ≤ R)
    (ht : 1 ≤ T) (hq : 1 ≤ Q) (hqt : Q ≤ T^23)
    (ha : T^334 ≤ a) (hcap : a≤ T^416) (ha' : a*Q^2 ≤ 2*T^393) (har : R*a = T^524*Q^2) :
    ‖∑ p ∈ Icc l r, e (2*a*Real.sqrt R*Real.sqrt ((p:ℝ)+w))‖ ≤
      1000000000*R/Q := by
  have ht0 := zero_lt_one.trans_le ht
  have hq0 := zero_lt_one.trans_le hq
  have ha0 : 0< a := lt_of_lt_of_le (by positivity) ha
  have hr0 : 0< R := by linarith
  have hr : (r:ℝ) ≤ 2*R := by linarith
  obtain ⟨h4,hu,hd⟩ := flank_limits ht hq hqt ha hcap ha' har
  change ‖oscFront (fun t => 2*a*Real.sqrt R*Real.sqrt (t+w)) l r‖ ≤ _
  refine quartic_descent (f:=fun t => 2*a*Real.sqrt R*Real.sqrt (t+w)) (Q:=Q) (R:=R) (L:=a/(32*R^3)) hl hlr hr hR hq h4 (by positivity) ?_ ?_
    (sqrt_jet4 hl hw ha0 hr0 h1 h2)
  · field_simp
    linarith only [hu,show 0 ≤ R^3 by positivity]
  · field_simp
    linarith only [hd]
set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem flank_prefix {a b : ℕ} {A w R T Q : ℝ} {S : Finset ℕ}
    (hw : 0 ≤ w) (hR : 16 ≤ R) (ht : 1 ≤ T) (hq : 1 ≤ Q) (hqt : Q ≤ T^23)
    (ha : T^334 ≤ (a:ℝ)) (hcap : (a:ℝ)≤ T^416)
    (har : Q=1 ∨ ((a:ℝ)*Q^2≤ 2*T^393 ∧ R*a = T^524*Q^2))
    (hs : S ⊆ arch a b A w R) (hc : ∀ i ∈ S, ∀ j ∈ S, ∀ k, i ≤ k → k ≤ j → k ∈ S) :
    ‖∑ p ∈ S, e (2*(a:ℝ)*Real.sqrt R*Real.sqrt ((p:ℝ)+w))‖ ≤ 1000000000*R/Q := by
  have hr0 : 0< R := by linarith
  have hq0 := zero_lt_one.trans_le hq
  rcases S.eq_empty_or_nonempty with he|hne
  · rw [he,sum_empty,norm_zero];positivity
  let l := S.min' hne
  let r := S.max' hne
  have hl : l ∈ S := S.min'_mem _
  have hr : r ∈ S := S.max'_mem _
  have h1 := (arch_mem.mp (hs hl)).1
  have h2 := (arch_mem.mp (hs hr)).1
  have hlr : l ≤ r := S.min'_le r hr
  have he : S = Icc l r := by
    ext k
    exact ⟨fun hk => mem_Icc.mpr ⟨S.min'_le k hk,S.le_max' k hk⟩,
      fun hk => hc l hl r hr k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2⟩
  rw [he]
  rcases har with h|h
  · rw [h,div_one]
    refine (norm_sum_le _ _).trans ?_
    simp_rw [norm_e,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc]
    have h3 : r+1-l ≤ ⌊2*R⌋₊ := by
      have := h1.1.1
      have := h2.1.2
      omega
    exact ((Nat.cast_le.mpr h3).trans (Nat.floor_le (by positivity))).trans (by linarith)
  exact flank_root_front h1.1.1 hlr hw h1.2.1 h2.2.2 hR ht hq hqt ha hcap h.1 h.2

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem flank_weighted {a b : ℕ} {A w R T Q : ℝ}
    (hw : 0 ≤ w) (hR : 16 ≤ R) (ht : 1 ≤ T) (hq : 1 ≤ Q) (hqt : Q ≤ T^23)
    (ha : T^334 ≤ (a:ℝ)) (hcap : (a:ℝ)≤ T^416) (hb : b ≤ 2*a) (hA : 0 < A)
    (har : Q=1 ∨ ((a:ℝ)*Q^2≤ 2*T^393 ∧ R*a = T^524*Q^2)) :
    ‖∑ p ∈ arch a b A w R, ((localWidth A w p : ℝ):ℂ) *
      e (2*(a:ℝ)*Real.sqrt R*Real.sqrt ((p:ℝ)+w))‖ ≤
      (4*Real.sqrt (a/R))*(1000000000*R/Q) := by
  have hr0 : 0 < R := by linarith
  have hq0 := zero_lt_one.trans_le hq
  have ht0 := zero_lt_one.trans_le ht
  have ha0 : 0 < (a:ℝ) := lt_of_lt_of_le (by positivity) ha
  let S := arch a b A w R
  let f := fun p : ℕ => e (2*(a:ℝ)*Real.sqrt R*Real.sqrt ((p:ℝ)+w))
  have h0 : ‖∑ p ∈ S, f p‖ ≤ 1000000000*R/Q :=
    flank_prefix hw hR ht hq hqt ha hcap har (Subset.refl S)
      (fun _ hi _ hj _ => arch_interval hA hw hi hj)
  have h1 (v : ℕ) : ‖∑ p ∈ front S v, f p‖ ≤ 1000000000*R/Q := by
    refine flank_prefix hw hR ht hq hqt ha hcap har (filter_subset _ _) ?_
    intro i hi j hj k hik hkj
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨arch_interval hA hw (mem_filter.mp hi).1 hj hik hkj,hkj.trans_lt hj'⟩
  refine weighted_front f (by positivity) S h0 h1 (localWidth A w)
    (4*Real.sqrt (a/R)) (by positivity) ?_ ?_
  · intro i hi
    obtain ⟨⟨_,hi1,_⟩,_,hi2⟩ := arch_mem.mp hi
    have hb' : (b:ℝ) ≤ 2*a := by exact_mod_cast hb
    refine ⟨Real.sqrt_nonneg _,?_⟩
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact (div_le_div₀ (by positivity) (hi2.trans hb') (by positivity) hi1).trans_eq (by field_simp;ring)
  intro i hi j _ hij
  exact (turn_anti hA hw (arch_mem.mp hi).1.1.1 hij).2


set_option maxHeartbeats 650000 in
set_option maxRecDepth 7600 in
theorem flank_dual {a b : ℕ} {A w R T G : ℝ}
    (hw : 0 ≤ w) (hR : 16 ≤ R) (ht : 1 ≤ T) (hg : 0 ≤ G)
    (ha : T^334 ≤ (a:ℝ)) (hcap : (a:ℝ)≤ T^416) (hb : b ≤ 2*a)
    (hA : A = R*(a:ℝ)^2) (har : R*a ≤ T^570) (hsmall : R*(a:ℝ)^2≤ 2*T^917 ∨ R*a≤ 16*T^524) :
    ‖dualAction a b A w G R‖ ≤ 64000000000*T^262 := by
  have hr0 : 0 < R := by linarith
  have ht0 := zero_lt_one.trans_le ht
  have ha0 : 0 < (a:ℝ) := lt_of_lt_of_le (by positivity) ha
  have hA0 : 0 < A := by rw [hA];positivity
  let Q := if R*a≤ 16*T^524 then 1 else max 1 (Real.sqrt (R*a)/T^262)
  have hq : 1 ≤ Q := by unfold Q;split;exact le_rfl;exact le_max_left _ _
  have hq0 := zero_lt_one.trans_le hq
  have hqt : Q ≤ T^23 := by
    unfold Q;split
    · exact one_le_pow₀ ht
    refine max_le (one_le_pow₀ ht) ?_
    rw [div_le_iff₀ (by positivity)]
    exact Real.sqrt_le_iff.mpr ⟨by positivity,har.trans_eq (by ring)⟩
  have he : Q=1 ∨ ((a:ℝ)*Q^2≤ 2*T^393 ∧ R*a = T^524*Q^2) := by
    by_cases hc : R*a≤ 16*T^524
    · exact Or.inl (ite_eq_left hc)
    have hsmall := hsmall.resolve_right hc
    rcases le_total (Real.sqrt (R*a)/T^262) 1 with h|h
    · exact Or.inl ((ite_eq_right hc).trans (max_eq_left h))
    right
    have hq2 : R*a=T^524*Q^2 := by
      unfold Q
      rw [ite_eq_right hc,max_eq_right h,div_pow,Real.sq_sqrt (by positivity)]
      field_simp
    refine ⟨?_,hq2⟩
    apply le_of_mul_le_mul_left _ (by positivity : 0< T^524)
    calc
      _ = R*(a:ℝ)^2 := by rw [mul_comm (a:ℝ),←mul_assoc,←hq2];ring
      _ ≤ _ := hsmall.trans_eq (by ring)
  have he' : Real.sqrt (a/R)*R ≤ 4*Q*T^262 := by
    have hx : Real.sqrt (a/R)*R = Real.sqrt (R*a) := by
      calc
        _ = Real.sqrt (a/R)*Real.sqrt (R^2) := by rw [Real.sqrt_sq hr0.le]
        _ = _ := by rw [← Real.sqrt_mul (by positivity)];congr 1;field_simp
    rw [hx]
    unfold Q
    split
    next hc => exact Real.sqrt_le_iff.mpr ⟨by positivity,hc.trans_eq (by ring)⟩
    have hm := le_max_right (1:ℝ) (Real.sqrt (R*a)/T^262)
    rw [←div_le_iff₀ (by positivity)]
    linarith only [hm,le_max_left (1:ℝ) (Real.sqrt (R*a)/T^262)]
  have hs : dualAction a b A w G R =
      (∑ p ∈ arch a b A w R, ((localWidth A w p : ℝ):ℂ) *
        e (2*(a:ℝ)*Real.sqrt R*Real.sqrt ((p:ℝ)+w))) * fresnel G := by
    unfold dualAction rootTerm arch
    rw [←sum_filter,sum_mul]
    refine sum_congr rfl fun p hp => ?_
    have hx : Real.sqrt (A*(p+w)) = Real.sqrt R*(a:ℝ)*Real.sqrt (p+w) := by
      rw [Real.sqrt_mul hA0.le,hA,Real.sqrt_mul hr0.le,Real.sqrt_sq ha0.le]
    rw [stationaryWave,hx,show 2*(Real.sqrt R*a*Real.sqrt (p+w)) =
      2*(a:ℝ)*Real.sqrt R*Real.sqrt (p+w) by ring]
    ring
  rw [hs,norm_mul]
  refine (mul_le_mul (flank_weighted hw hR ht hq hqt ha hcap hb hA0 he)
    (fresnel_norm hg) (norm_nonneg _) (by positivity)).trans ?_
  calc
    _ = 16000000000*(Real.sqrt (a/R)*R)/Q := by ring
    _ ≤ 16000000000*(4*Q*T^262)/Q := by gcongr
    _ = _ := by field_simp;norm_num


set_option maxHeartbeats 650000 in
set_option maxRecDepth 7600 in
theorem flank_rootAction (s : Sector) {N a b n : ℕ} {w : ℝ}
    (hN : 2 ≤ N) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) (hcap : b ≤ N.sqrt)
    (hn : n ∈ live s N a (cut N a)) (hn' : (n:ℝ) ≤ a/notch N)
    (hsmall : (n:ℝ)*N≤ 2*(slat N)^917 ∨ (n:ℝ)*N≤ 16*a*(slat N)^524) (hw : 0 ≤ w) :
    ‖rootAction s N a b n w‖ ≤ 64000000000*notch N := by
  obtain ⟨ht,hu,hv,h832,h416,h334,_⟩ := slat_props hN
  have hv0 : 0< notch N := zero_lt_one.trans_le (hu.trans hv)
  obtain ⟨_,_,_,_,_,_,hl⟩ := raw_parameters s hN ha hab hcap hn
  have ha0 : (0:ℝ)< a := by positivity
  have hval : amper s N n = rate s N n a*(a:ℝ)^2 :=
    (div_mul_cancel₀ _ (sq_pos_of_pos ha0).ne').symm
  have hlim : rate s N n a * a ≤ (slat N)^570 := by
    apply le_of_mul_le_mul_right _ ha0
    apply le_of_mul_le_mul_right _ hv0
    calc
      _ = amper s N n * notch N := by rw [hval];ring
      _ ≤ n*(N:ℝ)*notch N := mul_le_mul_of_nonneg_right
        (div_le_self (by positivity) (den_bounds s).1) hv0.le
      _ = n*notch N*N := by ring
      _ ≤ a*(N:ℝ) := mul_le_mul_of_nonneg_right ((le_div_iff₀ hv0).mp hn') (by positivity)
      _ = _ := by unfold notch;rw [←h832];ring
  unfold rootAction
  split
  next hr =>
    refine flank_dual hw hr ht (Real.sqrt_nonneg _) (h334.trans hl.le)
      ((by exact_mod_cast hab.trans hcap : (a:ℝ)≤ N.sqrt).trans
       ((Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' N : (N.sqrt:ℝ)^2≤ N)).trans h416.ge)) hb hval hlim ?_
    rcases hsmall with h|h
    · exact Or.inl (hval.ge.trans ((div_le_self (by positivity) (den_bounds s).1).trans h))
    right
    apply le_of_mul_le_mul_right _ ha0
    calc
      _ = amper s N n := by rw [hval];ring
      _ ≤ n*(N:ℝ) := div_le_self (by positivity) (den_bounds s).1
      _ ≤ _ := h.trans_eq (by ring)
  rw [norm_zero];positivity

set_option maxHeartbeats 650000 in
set_option maxRecDepth 7600 in
theorem flank_freq (s : Sector) {N a b n : ℕ}
    (hN : 2 ≤ N) (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) (hcap : b ≤ N.sqrt)
    (hn : 1 ≤ n) (hn' : (n:ℝ) ≤ a/notch N)
    (hsmall : (n:ℝ)*N≤ 2*(slat N)^917 ∨ (n:ℝ)*N≤ 16*a*(slat N)^524) :
    ‖freq (segment s a b) (arg s N) n‖ ≤ 260000000000*notch N := by
  obtain ⟨_,hu,hv,_⟩ := slat_props hN
  have hu0 := zero_lt_one.trans_le hu
  have hv0 := hu0.trans_le hv
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hua : U N ≤ a := hv.trans ((one_le_div hv0).mp (hn1.trans hn'))
  by_cases h : inside s N a n
  swap
  · exact (safe_sector s hN ha hab hb hcap hn hua h).trans (by linarith only [hv,hu])
  have hk : n ≤ cut N a := Nat.le_floor (hn'.trans
    (div_le_div_of_nonneg_left (by positivity) hu0 hv))
  have hnL := mem_live.mpr ⟨⟨hn,hk⟩,h⟩
  have he := freq_root_error s hN (by omega) hab hb hcap hnL
  have hs : ‖rootFreq s N a b n‖ ≤ 4*(64000000000*notch N) := by
    rw [rootFreq_eq]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ range 4, 64000000000*notch N := by
        refine sum_le_sum fun j _ => ?_
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (rootTwist_le s n j)).trans
          (flank_rootAction s hN (by omega) hab hb hcap hnL hn' hsmall (by unfold grid;positivity))
      _ = _ := by simp only [sum_const,nsmul_eq_mul,card_range,Nat.cast_ofNat]
  exact (norm_le_norm_sub_add _ (rootFreq s N a b n)).trans
    ((add_le_add he hs).trans (by linarith only [hv,hu]))

end Extreme

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- LadderGauge -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Rider

namespace Extreme


structure Gauge (D H P T t : ℝ) : Prop where
  base : 10^100≤ T
  flat : 1≤ D
  tall : T^85≤ H
  warm : T^524≤ P
  cool : P≤ T^570
  area : H*Real.sqrt D*T^416=P
  low : T^416/2≤ t
  high : t≤ T^416

variable {D H P T t x : ℝ}

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem Gauge.lens (g : Gauge D H P T t) (hx : 0< x) (he : x^5=P) :
    T^104≤ x ∧ x≤ T^114 ∧ 16*Real.sqrt D≤ x := by
  have ht : 1≤ T := by linarith [g.base]
  have hd := g.flat
  have h1 : T^104≤ x := by
    apply le_of_pow_le_pow_left₀ (by decide : 5≠(0:ℕ)) hx.le
    rw [he,←pow_mul]
    exact (pow_le_pow_right₀ ht (by decide : 104*5≤(524:ℕ))).trans g.warm
  have h2 : x≤ T^114 := by
    apply le_of_pow_le_pow_left₀ (by decide : 5≠(0:ℕ)) (by positivity)
    rw [he,←pow_mul]
    exact g.cool

  have hh : 0< H := lt_of_lt_of_le (by positivity) g.tall
  refine ⟨h1,h2,?_⟩
  apply le_of_mul_le_mul_right _ (by positivity : 0< H*T^416)
  calc
    _ = 16*x^5 := by rw [he,←g.area];ring
    _ = x*(16*x^4) := by ring
    _ ≤ x*(T^45*(T^114)^4) := by
      have h3 := le_self_pow₀ ht (by decide : (45:ℕ)≠0)
      gcongr;linarith only [g.base,h3]
    _ = x*(T^85*T^416) := by ring
    _ ≤ _ := by gcongr;exact g.tall

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem Gauge.cut (g : Gauge D H P T t) (hx : 0< x) (he : x^5=P) :
    ∃ Q : ℤ,16≤ Q ∧ x≤ Q*Real.sqrt D ∧ Q*Real.sqrt D≤ 2*x := by
  have hd := g.flat
  have hs := Real.sqrt_pos_of_pos (show 0< D by linarith)
  obtain ⟨_,_,h1⟩ := g.lens hx he
  let Q := ⌈x/Real.sqrt D⌉
  have h3 : x≤(Q:ℝ)*Real.sqrt D := (div_le_iff₀ hs).mp (Int.le_ceil _)
  have h4 : ((Q:ℝ)-1)*Real.sqrt D< x := (lt_div_iff₀ hs).mp (Int.ceil_lt_add_one (x/Real.sqrt D) |>
    fun h => by unfold Q;linarith)
  have h5 : (16:ℝ)≤ Q := le_of_mul_le_mul_right (h1.trans h3) hs
  exact ⟨Q,by exact_mod_cast h5,h3,by linarith⟩

variable {V U : ℝ}

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem Gauge.floor (g : Gauge D H P T t) (hx : 0< x) (he : x^5=P)
    (hv : x≤ V) (hv' : V≤ 2*x) (hu : U*V*T^416=P) :
    10^200≤ U := by
  have ht : 1≤ T := by linarith only [g.base]
  have hV := hx.trans_le hv
  have h1 : T^3≤ U := by
    apply le_of_mul_le_mul_right _ (by positivity : 0< V*T^416)
    calc
      _ ≤ T^3*(2*x*T^416) := by gcongr
      _ = x*(2*T^419) := by ring
      _ ≤ P := by
        have h4 : 2*T^419≤ x^4 := by
          apply le_of_pow_le_pow_left₀ (by decide : 5≠(0:ℕ)) (by positivity)
          calc
            _ = 32*T^2095 := by ring
            _ ≤ T*T^2095 := by gcongr;linarith only [g.base]
            _ = (T^524)^4 := by ring
            _ ≤ P^4 := pow_le_pow_left₀ (by positivity) g.warm 4
            _ = (x^4)^5 := by rw [←he];ring
        exact (mul_le_mul_of_nonneg_left h4 hx.le).trans_eq (by rw [←he];ring)
      _ = _ := by rw [←mul_assoc,hu]
  refine le_trans ?_ ((pow_le_pow_right₀ ht (by decide : (2:ℕ)≤ 3)).trans h1)
  exact (by ring : (10:ℝ)^200=(10^100)^2).le.trans
    (pow_le_pow_left₀ (by positivity) g.base 2)

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem Gauge.fit (g : Gauge D H P T t) (hx : 0< x) (he : x^5=P)
    (hv : x≤ V) (hu : U*V*T^416=P) :
    U^57≤ V^20 := by
  have ht : 1≤ T := by linarith only [g.base]
  have hV := hx.trans_le hv
  obtain ⟨_,hl,_⟩ := g.lens hx he
  apply le_of_mul_le_mul_right _ (by positivity : 0< V^57*(T^416)^57)
  calc
    _ = (U*V*T^416)^57 := by ring
    _ = x^77*x^208 := by rw [hu,←he];ring
    _ ≤ V^77*(T^114)^208 := by gcongr
    _ = _ := by ring

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem Gauge.broad (g : Gauge D H P T t) (hx : 0< x) (he : x^5=P)
    (hv : x≤ V) (hu : U*V*T^416=P) :
    D^5≤ V^5*U^3 := by
  have ht : 1≤ T := by linarith only [g.base]
  have hh : 0< H := lt_of_lt_of_le (by positivity) g.tall
  have hd := g.flat
  have hV := hx.trans_le hv
  obtain ⟨_,hl,_⟩ := g.lens hx he
  apply le_of_mul_le_mul_right _ (by positivity : 0< H^10*T^4160)
  calc
    _ = (H*Real.sqrt D*T^416)^10 := by
      rw [mul_pow,mul_pow,show Real.sqrt D^10=(Real.sqrt D^2)^5 by ring,
          Real.sq_sqrt (by positivity)]
      ring
    _ = x^2*x^33*x^15 := by rw [g.area,←he];ring
    _ ≤ V^2*(T^114)^33*x^15 := by gcongr
    _ = V^2*((T^85)^10*T^2912)*(U*V*T^416)^3 := by rw [hu,←he];ring
    _ ≤ V^2*(H^10*T^2912)*(U*V*T^416)^3 := by
      rw [hu,←he]
      gcongr
      exact g.tall
    _ = _ := by ring

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem Gauge.gain (g : Gauge D H P T t) (hx : 0< x) (he : x^5=P)
    (hv : x≤ V) (hv' : V≤ 2*x) (hu : U*V*T^416=P) :
    P^20 ≤ (2*T^262)^40*U^23 := by
  have ht : 1≤ T := by linarith only [g.base]
  have hV := hx.trans_le hv
  obtain ⟨_,hl,_⟩ := g.lens hx he
  apply le_of_mul_le_mul_right _ (by positivity : 0< V^23*T^9568)
  calc
    _ = (x^5)^20*(V^23*T^9568) := by rw [he]
    _ ≤ (x^5)^20*((2*x)^23*T^9568) := by gcongr
    _ = 2^23*x^8*T^9568*x^115 := by ring
    _ ≤ 2^40*(T^114)^8*T^9568*x^115 := by gcongr <;> norm_num
    _ = (2*T^262)^40*(U*V*T^416)^23 := by rw [hu,←he];ring
    _ = _ := by ring


end Extreme

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- LadderDeploy -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Rider

namespace Extreme


variable {D H P T t : ℝ}
set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem Gauge.deploy (g : Gauge D H P T t) :
    ∃ (Q : ℤ) (V u : ℝ), Rig Q D H t V u ∧ V≤ T^832 ∧ Real.sqrt P≤ 2*T^262*u^115 := by
  have ht : 1≤ T := by linarith [g.base]
  have hd := g.flat
  have hD : 0< D := by linarith
  have hp : 0< P := lt_of_lt_of_le (by positivity) g.warm
  let x := P^((5:ℕ):ℝ)⁻¹
  have hx : 0< x := by unfold x;positivity
  have he : x^5=P := Real.rpow_inv_natCast_pow hp.le (by decide)
  obtain ⟨_,hl,_⟩ := g.lens hx he
  obtain ⟨Q,hq,h1,h2⟩ := g.cut hx he
  let V := Q*Real.sqrt D
  let U := H/Q
  let u := U^((200:ℕ):ℝ)⁻¹
  have hq0 : (0:ℝ)< Q := by exact_mod_cast (show 0< Q by omega)
  have hV : 0< V := hx.trans_le h1
  have hu : U*V*T^416=P := by unfold U V;rw [←g.area];field_simp

  have hU := g.floor hx he h1 h2 hu
  have hU0 : 0< U := by linarith only [hU]
  have hu0 : 0< u := by unfold u;positivity
  have hdef : u^200=U := Real.rpow_inv_natCast_pow hU0.le (by decide)
  have hm : 10≤ u := by
    apply le_of_pow_le_pow_left₀ (by decide : (200:ℕ)≠0) hu0.le
    exact hU.trans_eq hdef.symm
  have hf : u^570≤ V := by
    apply le_of_pow_le_pow_left₀ (by decide : (20:ℕ)≠0) hV.le
    rw [show (u^570)^20=(u^200)^57 by ring,hdef]
    exact g.fit hx he h1 hu
  have hb : D≤ V*u^120 := by
    apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ)≠0) (by positivity)
    rw [mul_pow,show (u^120)^5=(u^200)^3 by ring,hdef]
    exact g.broad hx he h1 hu
  have hlow : V^4/64 ≤ t*U := by
    apply le_of_mul_le_mul_right _ hV
    have h3 : V^5 ≤ 32*P := (pow_le_pow_left₀ hV.le h2 5).trans_eq (by rw [←he];ring)
    linarith only [h3,hu,mul_le_mul_of_nonneg_right g.low (show 0≤ U*V by positivity)]
  have hhigh : t*U≤ V^4 := by
    apply le_of_mul_le_mul_right _ hV
    have h3 : P≤ V^5 := he.ge.trans (pow_le_pow_left₀ hx.le h1 5)
    linarith only [h3,hu,mul_le_mul_of_nonneg_right g.high (show 0≤ U*V by positivity)]

  have hcore : Core D t V u := ⟨hd,hm,hf,hb,by rwa [hdef],by rwa [hdef]⟩
  have hV' : V≤ 2*T^114 := h2.trans (by gcongr)
  refine ⟨Q,V,u,⟨hcore,hq,?_,?_⟩,?_,?_⟩
  · rw [hdef];unfold U;field_simp
  · unfold V;rw [mul_pow,Real.sq_sqrt hD.le,mul_comm]
  · exact hV'.trans ((mul_le_mul_of_nonneg_right (by linarith [g.base] : 2≤ T)
      (by positivity : 0≤ T^114)).trans ((by ring : T*T^114=T^115).le.trans
        (pow_le_pow_right₀ ht (by decide))))
  · refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    apply le_of_pow_le_pow_left₀ (by decide : (20:ℕ)≠0) (by positivity)
    refine (g.gain hx he h1 h2 hu).trans_eq ?_
    rw [←hdef];ring

end Extreme

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
