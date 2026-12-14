import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.SwitchGates

/-!
Recentered Farey estimate. The crossover on a denominator R is
L=floor(U/w), w²=Q/R. Below this height use the old cell with
C≈V and Z≈Vw². Above it switch bases; then ρ=2R'/Q≤ 4w, and there
are at most 2112 V²/ρ new riders. Their common grid is ≈V/ρ³ on
both sides. The medium shells pay only the square-root overhead U^(1/2),
including both orientation signs and all order-boundary hyperplanes.
-/

/- RigBasis5 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Rider
open scoped Classical
variable {Q σ : ℤ} {L j i W r k M C Z : ℕ} {X Y : Rider} {p x y : Ray} {P S : Finset Ray}
  {D H R T t a E F B : ℝ} {J : Finset Rider}


variable {V U G m l A : ℝ}

structure CoreFit (D t V U G : ℝ) : Prop where
  base : 1≤ D
  slim : D≤ V
  size : 1≤ G
  sq : U=G^2
  fit : U^3≤ V
  freq : 0≤ t
  low : V^4/64 ≤ t*U
  high : t*U≤ V^4

structure Rig (Q : ℤ) (D H t V U G : ℝ) : Prop extends CoreFit D t V U G where
  q : 16≤ Q
  width : H=Q*U
  square : D*(Q:ℝ)^2=V^2

theorem CoreFit.u (h : CoreFit D t V U G) : 1≤ U := by rw [h.sq];exact one_le_pow₀ h.size
theorem CoreFit.v (h : CoreFit D t V U G) : 1≤ V := h.base.trans h.slim
theorem CoreFit.gu (h : CoreFit D t V U G) : G≤ U := by
  rw [h.sq];exact le_self_pow₀ h.size (by decide)
theorem CoreFit.uv (h : CoreFit D t V U G) : U≤ V :=
  (le_self_pow₀ h.u (by decide : 3≠(0:ℕ))).trans h.fit

theorem Rig.gq (h : Rig Q D H t V U G) : G≤ Q := by
  have hy := h.v
  have hq : (0:ℝ)< Q := by exact_mod_cast (show 0< Q by linarith [h.q])
  have h1 : V ≤ (Q:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hy)
    rw [←pow_two,←h.square];gcongr;exact h.slim
  exact le_of_pow_le_pow_left₀ (by decide : 2≠(0:ℕ)) hq.le (h.sq.ge.trans (h.uv.trans h1))

/-- m,l are the lengths of the two integer sides, divided by U. -/
structure Bay (D R t V U G m l : ℝ) (M L : ℕ) : Prop extends CoreFit D t V U G where
  r : 2≤ R
  mp : 0< m
  lp : 0< l
  square : D*R^2*m^2=V^2
  ml : U*m≤ M
  mh : (M:ℝ)≤ 2*U*m
  ll : U*l/2≤ L
  lh : (L:ℝ)≤ 2*U*l
  flux : G*(m*l)^4≤ 100000*V^3

namespace Bay

theorem level (h : Bay D R t V U G m l M L) (hx : Mark D R X) :
    V/(8*m)≤ Real.sqrt X.level ∧ Real.sqrt X.level≤ 8*V/m := by
  have hd := h.base
  have hv := h.v
  have hm := h.mp
  have hr := h.r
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

theorem depths (h : Bay D R t V U G m l M L) (hx : Mark D R X) :
    V*m^2*l^2/32768≤ depth (depthScale t M L) X ∧
    depth (depthScale t M L) X≤ 16384*V*m^2*l^2 := by
  have hm := h.mp
  have hl := h.lp
  have hv := h.v
  have hu := h.u
  have ht := h.freq
  have hM : (0:ℝ)< M := (show 0< U*m by positivity).trans_le h.ml
  obtain ⟨h0,h1⟩ := h.level hx
  have hs : 0< Real.sqrt X.level := lt_of_lt_of_le (by positivity) h0
  unfold depth depthScale
  rw [div_div,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · calc
      _ ≤ V*m^2*l^2/32768*(2*U*m*(8*V/m)^3) := by gcongr;exact h.mh
      _ = 8*(U*l/2)^2*(V^4/64/U) := by field_simp;ring
      _ ≤ _ := by
        gcongr
        · exact h.ll
        · exact (div_le_iff₀ (by positivity)).mpr h.low
  · calc
      _ ≤ 8*(2*U*l)^2*(V^4/U) := by
        gcongr
        · exact h.lh
        · exact (le_div_iff₀ (by positivity)).mpr h.high
      _ = 16384*V*m^2*l^2*(U*m*(V/(8*m))^3) := by field_simp;norm_num
      _ ≤ _ := by gcongr;exact h.ml

theorem tail (h : Bay D R t V U G m l M L) (hx : Mark D R X) :
    128*t*(L:ℝ)^4/((Real.sqrt X.level)^7*M^3) ≤ 10^15/G := by
  have hm := h.mp
  have hl := h.lp
  have hv := h.v
  have hu := h.u
  have hg := h.size
  have ht := h.freq
  have hM : (0:ℝ)< M := (show 0< U*m by positivity).trans_le h.ml
  obtain ⟨h0,_⟩ := h.level hx
  have hs : 0< Real.sqrt X.level := lt_of_lt_of_le (by positivity) h0
  calc
    _ ≤ 128*t*(2*U*l)^4/((V/(8*m))^7*(U*m)^3) := by gcongr;exact h.lh;exact h.ml
    _ = (128*2^4*8^7)*(t*U)*(m*l)^4/V^7 := by field_simp
    _ ≤ (128*2^4*8^7)*V^4*(m*l)^4/V^7 := by gcongr _ * ?_ * _ / _;exact h.high
    _ = (128*2^4*8^7)*(m*l)^4/V^3 := by field_simp
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [h.flux,show 0≤ V^3 by positivity]

theorem tariff (h : Bay D R t V U G m l M L) (hj : Fleet D R J)
    (hr : R≤ W) (hv : V≤ W) (hm : (M:ℝ)≤ 2*W)
    (hml : L≤ M) (hl : 1≤ L) (hmc : M^2≤ C) (hmz : M*L^2≤ Z)
    (hc : 16≤ C) (hC : (C:ℝ) ≤ 2*10^13*(W:ℝ)^2)
    (hcz : Z*L≤ M*C) (hd : F≤ V*m^2*l^2/32768) (hZ : 16384*V*m^2*l^2≤ Z)
    (hf : 0< F) (ha : 1≤ A) (hmax : D*R^2≤(A*F)^2)
    (hmin : F≤ D*R^2) (hw : D≤ A*F) (hfc : F≤ C)
    (hsize : (J.card:ℝ)*(9*(M:ℝ)*L) ≤ 10^7*(V^2*U^2))
    (hcost : (J.card:ℝ)^2*A^2*D*R^2*(M:ℝ)^5*L*C*Z ≤ 10^43*V^8*U^6) :
    Tariff D R t F A V U G J W M L C Z := by
  have hg := h.size
  have hW := h.v.trans hv
  have hd0 := h.base
  have hM := hl.trans hml
  have hz : 1≤ Z := (one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ hl)).trans hmz
  have hM2 : (M:ℝ)≤ 2*(W:ℝ)^2 := hm.trans
    (by gcongr;exact le_self_pow₀ hW (by decide))
  obtain ⟨hL0,hL1⟩ := Stage.log_budget hW hM hc hM2 hC
  have hlog := Real.log_nonneg hW
  refine ⟨hj,h.r,hr,h.slim.trans hv,hm,hml,hl,hmc,hmz,hc,hz,hcz,
    fun X hx => hd.trans (h.depths (hj.mark X hx)).1,
    fun X hx => (h.depths (hj.mark X hx)).2.trans hZ,
    h.freq,hf,ha,hmax,hmin,hw,hfc,hg,?_,?_,fun X hx => h.tail (hj.mark X hx)⟩
  · have he : (V^2*U^2/G)^4=V^8*U^6 := by rw [h.sq];field_simp
    calc
      _ = 10^21*((J.card:ℝ)^2*A^2*D*R^2*(M:ℝ)^5*L*C*Z)*(rayLogs M C)^4 := by
        unfold rent;ring
      _ ≤ 10^21*(10^43*V^8*U^6)*(10^14*(1+Real.log W))^4 := by gcongr
      _ = _ := by unfold berth;rw [mul_pow _ (V^2*U^2/G),he];ring
  · exact (mul_le_mul_of_nonneg_right hsize (by positivity : 0≤ 10^15/G)).trans_eq (by ring)

end Bay


variable {w ρ : ℝ}

def plank (U w : ℝ) := ⌊U/w⌋₊

structure Keel (Q : ℤ) (D H R t V U G w : ℝ) : Prop extends Rig Q D H t V U G where
  radius : 2≤ R
  w1 : 1≤ w
  trim : w^2≤ G
  side : R*w^2=Q

namespace Keel

theorem rpos (h : Keel Q D H R t V U G w) : 0< R := by linarith [h.radius]
theorem qpos (h : Keel Q D H R t V U G w) : (0:ℝ)< Q := by
  exact_mod_cast (show 0< Q by linarith [h.q])
theorem wpos (h : Keel Q D H R t V U G w) : 0< w := zero_lt_one.trans_le h.w1

theorem order (h : Keel Q D H R t V U G w) : R≤ Q ∧ (Q:ℝ)≤ H := by
  have hq : R≤ Q := (le_mul_of_one_le_right h.rpos.le (one_le_pow₀ h.w1)).trans_eq h.side
  exact ⟨hq,by rw [h.width];exact le_mul_of_one_le_right h.qpos.le h.u⟩

theorem bridge (h : Keel Q D H R t V U G w) :
    1≤ plank U w ∧ plank U w≤ span H Q ∧ U/w/2≤ plank U w ∧ (plank U w:ℝ)≤ U/w ∧
    U/w < plank U w+1 := by
  have hw := h.wpos
  have hu := h.u
  have hq := h.qpos
  have hw1 := h.w1
  have h1 : w≤ U := (le_self_pow₀ hw1 (by decide : 2≠(0:ℕ))).trans (h.trim.trans h.gu)
  have h2 : 1≤ U/w := (one_le_div hw).mpr h1
  have h3 : 1≤ plank U w := Nat.le_floor (by simpa using h2)
  have h4 : (plank U w:ℝ) ≤ U/w := Nat.floor_le (by positivity)
  have h5 : U/w < plank U w+1 := Nat.lt_floor_add_one _
  have h6 : (1:ℝ)≤ plank U w := by exact_mod_cast h3
  have h7 : U/w≤ H/Q := by
    rw [h.width,mul_comm (Q:ℝ) U,mul_div_cancel_right₀ _ hq.ne']
    exact div_le_self (by positivity) hw1
  refine ⟨h3,?_,by linarith,h4,h5⟩
  exact_mod_cast h4.trans (h7.trans (span_range hq h.order.2).2.1)

theorem bay (h : Keel Q D H R t V U G w) :
    Bay D R t V U G (w^2) (1/w) (span H R) (plank U w) := by
  have hr := h.rpos
  have hw := h.wpos
  have hu := h.u
  have hv := h.v
  have hg := h.size
  obtain ⟨_,hm,hm'⟩ := span_range hr (h.order.1.trans h.order.2)
  obtain ⟨_,_,hl,hl',_⟩ := h.bridge
  have he : H/R=U*w^2 := by rw [h.width,←h.side];field_simp
  have he' : 2*H/R=2*U*w^2 := by rw [mul_div_assoc,he,mul_assoc]
  refine ⟨h.toCoreFit,h.radius,by positivity,by positivity,?_,
    he.ge.trans hm,hm'.trans he'.le,by rwa [←div_eq_mul_one_div],?_,?_⟩
  · rw [mul_assoc,←mul_pow,h.side,h.square]
  · rw [←div_eq_mul_one_div]
    exact hl'.trans (div_le_div_of_nonneg_right (by linarith) hw.le)
  have he'' : w^2*(1/w)=w := by field_simp
  rw [he'']
  have h1 : w^4≤ U := by
    rw [show w^4=(w^2)^2 by ring,h.sq];gcongr;exact h.trim
  calc
    _ ≤ U*U := mul_le_mul h.gu h1 (by positivity) (by positivity)
    _ = U^2 := by ring
    _ ≤ U^3 := pow_le_pow_right₀ hu (by decide)
    _ ≤ V := h.fit
    _ ≤ _ := by
      exact (le_self_pow₀ hv (by decide : (3:ℕ)≠0)).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num))

end Keel

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- RigOld3 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Rider
open scoped Classical
variable {Q σ : ℤ} {L j i W r k M C Z : ℕ} {X Y : Rider} {p x y : Ray} {P S : Finset Ray}
  {D H R T t a E F B : ℝ} {J : Finset Rider}


variable {V U G w : ℝ}

theorem ceil_active {v : ℝ} (hv : 1≤ v) :
    v≤⌈v⌉₊ ∧ (⌈v⌉₊:ℝ)≤ 2*v :=
  ⟨Nat.le_ceil v,(Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)⟩

theorem span_cap (hR : 1≤ R) (hh : H≤ W) (hH : 0< H) :
    (span H R:ℝ)≤ 2*W := by
  have hr : 0< R := by linarith
  exact (Nat.floor_le (by positivity : 0≤ 2*H/R)).trans
    ((div_le_self (by positivity) hR).trans (by gcongr))

def oldHue (V : ℝ) := ⌈10^8*V⌉₊
def oldBand (V w : ℝ) := ⌈10^6*V*w^2⌉₊

namespace Keel

set_option maxHeartbeats 1200000 in
theorem pay (h : Keel Q D H R t V U G w) (hj : Fleet D R J)
    (hv : V≤ W) (hh : H≤ W) :
    Tariff D R t (V/10^6) (10^6) V U G J W (span H R) (plank U w)
      (oldHue V) (oldBand V w) := by
  have hu := h.u
  have hy := h.v
  have hd := h.base
  have hg := h.size
  have hw := h.wpos
  have hw1 := h.w1
  have hr := h.rpos
  have hv0 := zero_lt_one.trans_le hy
  have hb := h.bay
  have hw2 : 1≤ w^2 := one_le_pow₀ hw1
  have hi := (h.order.1.trans h.order.2).trans hh
  have hW := hy.trans hv
  have hr1 : 1≤ R := by linarith [h.radius]
  have hm := span_cap hr1 hh (h.qpos.trans_le h.order.2)
  obtain ⟨hL,hL',_,hls,_⟩ := h.bridge
  have hml := hL'.trans (span_order hr h.order.1 (h.qpos.trans_le h.order.2))
  have hC0 : (16:ℝ) ≤ 10^8*V := by linarith
  obtain ⟨hc1,hc2⟩ := ceil_active (show 1≤ 10^8*V by linarith)
  have hZ0 : (1:ℝ) ≤ 10^6*V*w^2 :=
    one_le_mul_of_one_le_of_one_le (by linarith) hw2
  obtain ⟨hz1,hz2⟩ := ceil_active hZ0
  have hc : 16≤ oldHue V := by exact_mod_cast (show (16:ℝ) ≤ oldHue V from hC0.trans hc1)
  have hC : (oldHue V:ℝ) ≤ 2*10^13*(W:ℝ)^2 :=
    hc2.trans (by
      rw [←mul_assoc]
      exact mul_le_mul (by norm_num) (hv.trans (le_self_pow₀ hW (by decide : 2≠(0:ℕ))))
        hv0.le (by positivity))
  have h4 : w^4≤ U := by rw [show w^4=(w^2)^2 by ring,h.sq];gcongr;exact h.trim
  have h5 : D*R^2=V^2/w^4 := (eq_div_iff (by positivity)).mpr (by
    rw [show w^4=(w^2)^2 by ring];exact hb.square)
  have h6 : V/10^6≤ D*R^2 := by
    rw [h5,le_div_iff₀ (by positivity)]
    exact (mul_le_mul (div_le_self (by positivity) (by norm_num)) (h4.trans h.uv)
      (by positivity) (by positivity)).trans_eq (by ring)
  have h7 : D*R^2≤ V^2 := by rw [h5];exact div_le_self (by positivity) (one_le_pow₀ hw1)
  have h8 : (J.card:ℝ)≤ 132*(V^2/w^4) := by
    rw [←h5,←mul_assoc];exact hj.card
  have h9 : (w^2)^2*(1/w)^2=w^2 := by field_simp
  have h10 : (10:ℝ)^6*(V/10^6)=V := by ring
  refine hb.tariff hj hi hv hm hml hL ?_ ?_ hc hC ?_ ?_ ?_ (by positivity) (by norm_num)
    (by rw [h10];exact h7) h6 (by rw [h10];exact h.slim) (by linarith [show 16≤(oldHue V:ℝ) by exact_mod_cast hc,show 10^8*V≤(oldHue V:ℝ) from hc1]) ?_ ?_
  · suffices (span H R:ℝ)^2 ≤ oldHue V by exact_mod_cast this
    calc
      _ ≤ (2*U*w^2)^2 := by gcongr;exact hb.mh
      _ = 4*U^2*w^4 := by ring
      _ ≤ 4*U^2*U := by gcongr
      _ = 4*U^3 := by ring
      _ ≤ 10^8*V := by gcongr;norm_num;exact h.fit
      _ ≤ _ := hc1
  · suffices (span H R:ℝ)*(plank U w:ℝ)^2 ≤ oldBand V w by exact_mod_cast this
    calc
      _ ≤ 2*U*w^2*(U/w)^2 := by gcongr;exact hb.mh
      _ = 2*U^3 := by field_simp
      _ ≤ 10^6*V := by gcongr;norm_num;exact h.fit
      _ ≤ 10^6*V*w^2 := le_mul_of_one_le_right (by positivity) hw2
      _ ≤ _ := hz1
  · suffices (oldBand V w:ℝ)*plank U w≤(span H R:ℝ)*oldHue V by exact_mod_cast this
    calc
      _ ≤ 2*(10^6*V*w^2)*(U/w) := mul_le_mul hz2 hls (by positivity) (by positivity)
      _ = U*w*(2*10^6*V) := by field_simp
      _ ≤ U*w^2*(10^8*V) := by gcongr;exact le_self_pow₀ hw1 (by decide);norm_num
      _ ≤ _ := mul_le_mul hb.ml hc1 (by positivity) (by positivity)
  · rw [mul_assoc V,h9]
    linarith [le_mul_of_one_le_right hv0.le hw2]
  · rw [mul_assoc (16384*V),h9]
    exact le_trans (by gcongr;norm_num) hz1
  · calc
      _ ≤ 132*(V^2/w^4)*(9*(2*U*w^2)*(U/w)) := by gcongr;exact hb.mh
      _ = 2376*(V^2*U^2)/w^3 := by field_simp;ring
      _ ≤ 2376*(V^2*U^2) := div_le_self (by positivity) (one_le_pow₀ hw1)
      _ ≤ _ := by gcongr;norm_num
  · rw [mul_assoc _ D (R^2),h5]
    calc
      _ ≤ (132*(V^2/w^4))^2*(10^6)^2*(V^2/w^4)*(2*U*w^2)^5*(U/w)*
          (2*(10^8*V))*(2*(10^6*V*w^2)) := by
        unfold oldHue oldBand
        gcongr;exact hb.mh
      _ = (132^2*(10^6)^2*2^7*10^14)*V^8*U^6/w := by field_simp
      _ ≤ _ := (div_le_self (by positivity) hw1).trans (by gcongr;norm_num)

end Keel

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- RigNew2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Rider
open scoped Classical
variable {Q σ : ℤ} {L j i W r k M C Z : ℕ} {X Y : Rider} {p x y : Ray} {P S : Finset Ray}
  {D H R T t a E F B : ℝ} {J : Finset Rider}


variable {V U G w ρ R' : ℝ}

structure Foil (D H R t V U G ρ : ℝ) : Prop extends CoreFit D t V U G where
  radius : 2≤ R
  one : 1≤ ρ
  height : R≤ H
  square : D*R^2=V^2*ρ^2/4
  width : H/R=U*(2/ρ)
  range : ρ^3≤ 64*V

theorem Keel.foil (h : Keel Q D H R t V U G w) (hr : (Q:ℝ)≤ 2*R') (hr' : R'≤ H)
    (hside : R'*(plank U w+1)≤ 2*H) (hj : (J.card:ℝ)≤ 264*D*R*R') :
    Foil D H R' t V U G (2*R'/Q) ∧ (J.card:ℝ)≤ 2112*V^2/(2*R'/Q) := by
  have hq : (16:ℝ)≤ Q := by exact_mod_cast h.q
  have hq0 := h.qpos
  have hr0 : 0< R' := by linarith
  have hu := h.u
  have hw := h.wpos
  have hv := h.v
  have hg := h.size
  have hd := h.base
  have hR := h.rpos
  have h1 : 2*R'/Q≤ 4*w := by
    have h2 : R'*(U/w)≤ 2*H :=
      (mul_le_mul_of_nonneg_left h.bridge.2.2.2.2.le hr0.le).trans hside
    rw [h.width,←mul_div_assoc,div_le_iff₀ hw] at h2
    rw [div_le_iff₀ hq0]
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hu);linarith
  have h3 : R'≤ 2*w*Q := by linarith [(div_le_iff₀ hq0).mp h1]
  have h4 : w^3 ≤ V := by
    have hw' : w≤ U := (le_self_pow₀ h.w1 (by decide : 2≠(0:ℕ))).trans (h.trim.trans h.gu)
    exact (pow_le_pow_left₀ hw.le hw' 3).trans h.fit
  refine ⟨⟨h.toCoreFit,by linarith,(one_le_div hq0).mpr hr,hr',?_,?_,?_⟩,?_⟩
  · rw [←h.square];field_simp;norm_num
  · rw [h.width];field_simp
  · exact (pow_le_pow_left₀ (by positivity) h1 3).trans
      ((by ring : (4*w)^3=64*w^3).le.trans (by gcongr))
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ 264*D*R*(2*w*Q)*(2*(2*w*Q)/Q) := by gcongr;exact hj.trans (by gcongr)
    _ = 2112*(D*(R*w^2)*Q) := by field_simp;ring
    _ = 2112*V^2 := by rw [h.side,←h.square];ring

namespace Foil

theorem bay (h : Foil D H R t V U G ρ) :
    Bay D R t V U G (2/ρ) (2/ρ) (span H R) (span H R) := by
  have hr : 0< R := by linarith [h.radius]
  have hu := h.u
  have hv := h.v
  have hg := h.size
  have hρ := h.one
  have hρ0 := zero_lt_one.trans_le hρ
  obtain ⟨_,hm,hm'⟩ := span_range hr h.height
  rw [h.width] at hm
  rw [mul_div_assoc,h.width,←mul_assoc] at hm'
  refine ⟨h.toCoreFit,h.radius,by positivity,by positivity,?_,hm,hm',
      (div_le_self (by positivity) (by norm_num)).trans hm,hm',?_⟩
  · rw [h.square];field_simp;norm_num
  have h2 : 2/ρ≤ 2 := div_le_self (by norm_num) hρ
  calc
    _ ≤ V*(2*2)^4 := by gcongr;exact h.gu.trans h.uv
    _ = 256*V := by ring
    _ ≤ _ := mul_le_mul (by norm_num) (le_self_pow₀ hv (by decide)) (by positivity) (by positivity)

def stripes (V ρ : ℝ) := ⌈10^8*V/ρ^3⌉₊

set_option maxHeartbeats 1200000 in
theorem pay (h : Foil D H R t V U G ρ) (hj : Fleet D R J)
    (hJ : (J.card:ℝ)≤ 2112*V^2/ρ) (hv : V≤ W) (hh : H≤ W) :
    Tariff D R t (V/(10^6*ρ^4)) (10^6*ρ^5) V U G J W (span H R) (span H R)
      (stripes V ρ) (stripes V ρ) := by
  have hu := h.u
  have hy := h.v
  have hd := h.base
  have hg := h.size
  have hρ := h.one
  have hρ0 := zero_lt_one.trans_le hρ
  have hr : 1≤ R := by linarith [h.radius]
  have hv0 := zero_lt_one.trans_le hy
  have hh0 : 0< H := (zero_lt_one.trans_le hr).trans_le h.height
  have hb := h.bay
  have hW := hy.trans hv
  have hm := span_cap hr hh hh0
  have hm1 := (span_range (zero_lt_one.trans_le hr) h.height).1
  have hM : (span H R:ℝ)≤ 4*U/ρ := hb.mh.trans_eq (by ring)
  have hC0 : 16≤ 10^8*V/ρ^3 := (le_div_iff₀ (by positivity)).mpr (by linarith [h.range])
  obtain ⟨hc1,hc2⟩ := ceil_active (show 1≤ 10^8*V/ρ^3 by linarith)
  have hc : 16≤ stripes V ρ := by exact_mod_cast (show (16:ℝ) ≤ stripes V ρ from hC0.trans hc1)
  have hC : (stripes V ρ:ℝ) ≤ 2*10^13*(W:ℝ)^2 := by
    calc
      _ ≤ 2*(10^8*V/ρ^3) := hc2
      _ ≤ 2*(10^8*V) := by gcongr;exact div_le_self (by positivity) (one_le_pow₀ hρ)
      _ = 2*10^8*V := by ring
      _ ≤ _ := mul_le_mul (by norm_num) (hv.trans (le_self_pow₀ hW (by decide))) hv0.le
        (by positivity)
  have h3 : (span H R:ℝ)^3≤ stripes V ρ := by
    calc
      _ ≤ (4*U/ρ)^3 := by gcongr
      _ = 64*U^3/ρ^3 := by ring
      _ ≤ 10^8*V/ρ^3 := by gcongr;norm_num;exact h.fit
      _ ≤ _ := hc1
  have h3' : (span H R)^3≤ stripes V ρ := by exact_mod_cast h3
  have h2 : (span H R)^2≤ stripes V ρ :=
    (pow_le_pow_right₀ hm1 (by decide : (2:ℕ)≤ 3)).trans h3'
  have h10 : 10^6*ρ^5*(V/(10^6*ρ^4))=V*ρ := by field_simp
  have h11 : 0< V/(10^6*ρ^4) := by positivity
  have h12 : V/(10^6*ρ^4)≤ D*R^2 := by
    rw [h.square]
    calc
      _ ≤ V/(10^6*1) :=
        div_le_div_of_nonneg_left hv0.le (by norm_num)
          (mul_le_mul_of_nonneg_left (one_le_pow₀ hρ) (by norm_num))
      _ ≤ V/4 := div_le_div_of_nonneg_left hv0.le (by norm_num) (by norm_num)
      _ ≤ _ := div_le_div_of_nonneg_right
        ((le_self_pow₀ hy (by decide : 2≠(0:ℕ))).trans
          (le_mul_of_one_le_right (sq_nonneg V) (one_le_pow₀ hρ))) (by norm_num)
  have h13 : V/(10^6*ρ^4)≤ 10^8*V/ρ^3 := by
    field_simp
    linarith
  refine hb.tariff hj (h.height.trans hh) hv hm le_rfl hm1 h2 (by rwa [←pow_succ']) hc hC
    (by rw [mul_comm]) ?_ ?_ h11
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hρ)) ?_ h12 ?_
    (h13.trans hc1) ?_ ?_
  · field_simp;norm_num
  · refine le_trans ?_ hc1
    field_simp
    linarith
  · rw [h10,h.square,mul_pow];exact div_le_self (by positivity) (by norm_num)
  · rw [h10];exact h.slim.trans (le_mul_of_one_le_right hv0.le hρ)
  · calc
      _ ≤ 2112*V^2/ρ*(9*(4*U/ρ)*(4*U/ρ)) := by gcongr
      _ = 304128*(V^2*U^2)/ρ^3 := by field_simp;ring
      _ ≤ 304128*(V^2*U^2) := div_le_self (by positivity) (one_le_pow₀ hρ)
      _ ≤ _ := by gcongr;norm_num
  · rw [mul_assoc _ D (R^2),h.square]
    calc
      _ ≤ (2112*V^2/ρ)^2*(10^6*ρ^5)^2*(V^2*ρ^2/4)*(4*U/ρ)^5*(4*U/ρ)*
          (2*(10^8*V/ρ^3))*(2*(10^8*V/ρ^3)) := by
        unfold stripes
        gcongr
      _ = (2112^2*(10^6)^2*4^6*10^16)*V^8*U^6/ρ^2 := by field_simp;norm_num
      _ ≤ _ := (div_le_self (by positivity) (one_le_pow₀ hρ)).trans (by gcongr;norm_num)

end Foil


theorem Trail.switch_slab (g : Trail Q D H P) (hi : (σ,j) ∈ P.image (index Q))
    (h : Keel Q D H (shell j) t V U G w) (hp : Polygon P W r k)
    (hv : V≤ W) (hh : H≤ W) (a : ℝ) :
    ‖∑ p ∈ route Q P σ j,tone t a p‖ ≤ ((W.log2:ℝ)+2)*(dues W (k+1)*(V^2*U^2/G)) := by
  have hg := h.size
  have hd := dues_le W (k+1) (h.v.trans hv)
  have hd0 : 0< dues W (k+1) := by linarith
  obtain ⟨hL,hL',_,_,_⟩ := h.bridge
  have hL2 : plank U w≤ 2*W := by
    have h1 : (1:ℝ)≤ Q := by exact_mod_cast g.Qpos
    exact hL'.trans (by exact_mod_cast span_cap h1 hh g.Hpos)
  refine g.split_total hL hh (by positivity)
    (g.short_fee hi hp hh hL' (h.pay (g.fleet σ j) hv hh) a) ?_
  intro i hidx
  obtain ⟨p,hp',rfl⟩ := mem_image.mp hidx
  have hc := g.landed hL (mem_filter.mpr ⟨hp',rfl⟩ :
    p ∈ classPart Q σ P j (plank U w) (nextIndex Q σ p))
  have hh1 := hc.mark.qlo.trans (Int.le_floor.mp hc.ready.small)
  have hh2 : (Q:ℝ)≤ 2*shell (nextIndex Q σ p) :=
    (by exact_mod_cast hc.lead.le : (Q:ℝ)≤(nextRider Q σ p).q).trans hc.mark.qhi
  have hh3 := (mul_le_mul_of_nonneg_right hc.mark.qlo
    (by positivity : 0≤(plank U w:ℝ)+1)).trans hc.crown
  obtain ⟨hfoil,hJ⟩ := h.foil hh2 hh1 hh3 (g.new_card hL σ j _)
  exact g.new_fee hi hp hh hL hL2 (hfoil.pay (g.new_fleet hL σ j _) hJ hv hh) a

theorem Trail.switch_shell (g : Trail Q D H P) (hi : (σ,j) ∈ P.image (index Q))
    (h : Rig Q D H t V U G) (hp : Polygon P W r k)
    (hv : V≤ W) (hh : H≤ W) (a : ℝ) :
    ‖∑ p ∈ route Q P σ j,tone t a p‖ ≤ ((W.log2:ℝ)+2)*(dues W (k+1)*(V^2*U^2/G)) := by
  have hg := h.size
  have hd := dues_le W (k+1) (h.v.trans hv)
  have hd0 : 0< dues W (k+1) := by linarith
  have hq : (0:ℝ)< Q := by exact_mod_cast (show 0< Q from g.Qpos)
  have h0 := g.Hpos
  have hr := shell_pos j
  have hr' := (g.bounds hi).2
  have hd' := g.hD
  by_cases hsmall : G*shell j≤ Q
  · refine (g.loose hi t a).trans ?_
    have hm := (span_range hr (hr'.trans g.hH)).2.2
    have hl := (span_range hq g.hH).2.2
    have he : D*H^2=V^2*U^2 := by rw [h.width,mul_pow,←mul_assoc,h.square]
    calc
      _ ≤ 1188*D*(shell j)^2*(2*H/shell j)*(2*H/Q) := by gcongr
      _ = 4752*(D*H^2)*shell j/Q := by field_simp;ring
      _ ≤ 4752*(D*H^2/G) := by
        rw [div_le_iff₀ hq,mul_div_assoc',div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
        exact (by ring : 4752*(D*H^2)*shell j*G=4752*(D*H^2)*(G*shell j)).le.trans (by gcongr)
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
  have hk : Keel Q D H (shell j) t V U G w :=
    ⟨h,hr2,hw,hw2.le.trans ((div_le_iff₀ hr).mpr (not_le.mp hsmall).le),
      by rw [hw2];field_simp⟩
  exact g.switch_slab hi hk hp hv hh a

theorem Trail.switch_packet (g : Trail Q D H P) (h : Rig Q D H t V U G)
    (hp : Polygon P W r k) (hv : V≤ W) (hh : H≤ W) (a : ℝ) :
    ‖∑ p ∈ P,tone t a p‖ ≤
      2*((Q.toNat.log2:ℝ)+1)*((W.log2:ℝ)+2)*dues W (k+1)*(D*H^2/G) := by
  have hg := h.size
  have hd := dues_le W (k+1) (h.v.trans hv)
  have hd0 : 0< dues W (k+1) := by linarith
  have he : D*H^2=V^2*U^2 := by rw [h.width,mul_pow,←mul_assoc,h.square]
  rw [he,mul_assoc (2*_ * _),mul_assoc (2*_) ]
  exact g.total (by positivity) (fun σ j hi => g.switch_shell hi h hp hv hh a)

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
