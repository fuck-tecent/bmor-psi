import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.FareyPhaseGate

/-!
Power saving on an actual square-root packet.
For H ≤ n ≤ 2H, D n/4 ≤ k ≤ 4D n with arbitrary integral polygonal cuts
and a mod-four tag on k, the sums of e(a n + t √(n k)) are bounded by
polylogarithms times D H² / G. Here G=(H/Q)^(1/3) and √D Q is
comparable to (t H √D)^(1/5), under the stated scale inequalities.
The small denominator tail is bounded by cardinality; all other dyadic
shells are estimated via the sampled fourth moment including roundoff.
-/

/- RiderScale -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


namespace Rider

/-- Y=√D Q, U=H/Q, G=U^(1/3). -/
structure Scale (Q : ℤ) (D H t Y U G : ℝ) : Prop where
  q : 16≤ Q
  base : 1≤ D
  slim : D≤ Y
  size : 1≤ G
  cube : U=G^3
  fit : U^3≤ Y
  width : H=Q*U
  square : D*(Q:ℝ)^2=Y^2
  freq : 0≤ t
  low : 512*Y^4≤ t*U
  high : t*U≤ 10^7*Y^4

/-- z=Q/R records the shell deficit. -/
structure Stage (D R t Y U G z : ℝ) (M L : ℕ) : Prop where
  base : 1≤ D
  slim : D≤ Y
  size : 1≤ G
  cube : U=G^3
  fit : U^3≤ Y
  height : 0< R
  one : 1≤ z
  square : D*R^2*z^2=Y^2
  mlo : U*z≤ M
  mhi : (M:ℝ)≤ 2*U*z
  llo : U≤ L
  lhi : (L:ℝ)≤ 2*U
  freq : 0≤ t
  low : 512*Y^4≤ t*U
  high : t*U≤ 10^7*Y^4

variable {Q : ℤ} {D H R t Y U G z : ℝ} {M L : ℕ}

theorem Scale.u (h : Scale Q D H t Y U G) : 1≤ U := by rw [h.cube];exact one_le_pow₀ h.size

theorem Scale.gq (h : Scale Q D H t Y U G) : G≤ Q := by
  have hd := h.base
  have hy := hd.trans h.slim
  have hy0 : 0< Y := by linarith
  have hq : (0:ℝ)< Q := by exact_mod_cast (show 0< Q by linarith [h.q])
  have h1 : G^2 ≤ U^3 := by rw [h.cube,←pow_mul];exact pow_le_pow_right₀ h.size (by decide)
  have h2 : Y ≤ (Q:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ hy0
    rw [←sq,←h.square]
    gcongr;exact h.slim
  exact le_of_pow_le_pow_left₀ (by decide : 2≠(0:ℕ)) hq.le (h1.trans (h.fit.trans h2))

theorem Scale.stage (h : Scale Q D H t Y U G) (hr : 0< R) (hrq : R≤ Q) :
    Stage D R t Y U G ((Q:ℝ)/R) (span H R) (span H Q) := by
  have hq := hr.trans_le hrq
  have hh : (Q:ℝ)≤ H := h.width.symm ▸ le_mul_of_one_le_right hq.le h.u
  have hx := span_range hr (hrq.trans hh)
  have hy := span_range hq hh
  have h1 : U*((Q:ℝ)/R)=H/R := by rw [h.width];ring
  have h2 : H/Q=U := by rw [h.width];field_simp
  refine ⟨h.base,h.slim,h.size,h.cube,h.fit,hr,(one_le_div hr).mpr hrq,?_,h1.le.trans hx.2.1,
    hx.2.2.trans ?_,h2.ge.trans hy.2.1,hy.2.2.trans ?_,h.freq,h.low,h.high⟩
  · rw [←h.square,div_pow];field_simp
  · rw [mul_assoc 2 U,h1,mul_div_assoc]
  · rw [mul_div_assoc,h2]

namespace Stage

theorem u (h : Stage D R t Y U G z M L) : 1≤ U := by rw [h.cube];exact one_le_pow₀ h.size
theorem y (h : Stage D R t Y U G z M L) : 1≤ Y := h.base.trans h.slim
theorem uY (h : Stage D R t Y U G z M L) : U≤ Y :=
  (le_self_pow₀ h.u (by decide : 3≠(0:ℕ))).trans h.fit
theorem gU (h : Stage D R t Y U G z M L) : G≤ U := by
  rw [h.cube];exact le_self_pow₀ h.size (by decide)

theorem short (h : Stage D R t Y U G z M L) (hz : z≤ G) :
    D*R^2≤ Y^2 ∧ Y≤ D*R^2 := by
  have hy := h.y
  have hd := h.base
  have hz0 := h.one
  have h1 : z^2≤ Y :=
    (pow_le_pow_left₀ (by linarith) (hz.trans h.gU) 2).trans
      ((pow_le_pow_right₀ h.u (by decide : 2≤(3:ℕ))).trans h.fit)
  constructor
  · rw [←h.square]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hz0)
  · apply le_of_mul_le_mul_right _ (show 0< z^2 by positivity)
    rw [h.square,sq Y]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)

theorem total (h : Stage D R t Y U G z M L) :
    1188*D*R^2*(M:ℝ)*L ≤ 4752*Y^2*U^2/z := by
  have hu := h.u
  have hz := h.one
  have hd := h.base
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ 1188*D*R^2*(2*U*z)*(2*U)*z := by gcongr;exact h.mhi;exact h.lhi
    _ = _ := by rw [←h.square];ring

theorem long (h : Stage D R t Y U G z M L) (hz : G≤ z) :
    1188*D*R^2*(M:ℝ)*L ≤ 4752*Y^2*U^2/G := by
  have hg := h.size
  exact h.total.trans (by gcongr)

theorem level (h : Stage D R t Y U G z M L) {X : Rider} (hx : Mark D R X) :
    Y/(8*z) ≤ Real.sqrt X.level ∧ Real.sqrt X.level ≤ 8*Y/z := by
  have hd := h.base
  have hy := h.y
  have hz := h.one
  have hr := h.height
  have hD : 0< D := by linarith
  obtain ⟨h1,h2⟩ := hx.level_box hr hD
  have hx0 : 0< X.level := lt_of_lt_of_le (by positivity) h1
  constructor
  · apply Real.le_sqrt_of_sq_le
    rw [div_pow,div_le_iff₀ (by positivity),←h.square,mul_pow]
    calc
      _ = D*R^2/64*(8^2*z^2) := by ring
      _ ≤ _ := by gcongr;linarith
  · apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    rw [div_pow,mul_pow,le_div_iff₀ (by positivity),←h.square]
    exact (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans (by ring_nf;exact le_rfl)

end Stage
end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- RiderPaint2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


namespace Rider

def paints (Y z : ℝ) := ⌈10^13*Y*z⌉₊
def bands (Y z : ℝ) := ⌈10^12*Y*z^2⌉₊

namespace Stage
variable {D R t Y U G z : ℝ} {M L : ℕ}

theorem paint_box (hy : 1≤ Y) (hz : 1≤ z) :
    10^13*Y*z ≤ paints Y z ∧ (paints Y z:ℝ) ≤ 2*10^13*Y*z ∧
    10^12*Y*z^2 ≤ bands Y z ∧ (bands Y z:ℝ) ≤ 2*10^12*Y*z^2 ∧
    16≤ paints Y z ∧ 1≤ bands Y z ∧ Y ≤ paints Y z := by
  have h1 : 10^13*Y*z ≤ paints Y z := Nat.le_ceil _
  have h2 : 10^12*Y*z^2 ≤ bands Y z := Nat.le_ceil _
  have h3 : 1≤ Y*z := one_le_mul_of_one_le_of_one_le hy hz
  have h4 : 1≤ Y*z^2 := one_le_mul_of_one_le_of_one_le hy (one_le_pow₀ hz)
  have h5 : (paints Y z:ℝ)< 10^13*Y*z+1 := Nat.ceil_lt_add_one (by positivity)
  have h6 : (bands Y z:ℝ)< 10^12*Y*z^2+1 := Nat.ceil_lt_add_one (by positivity)
  have h7 : (16:ℝ)≤ paints Y z := by linarith
  have h8 : (1:ℝ)≤ bands Y z := by linarith
  exact ⟨h1,by linarith,h2,by linarith,by exact_mod_cast h7,by exact_mod_cast h8,
    by linarith [le_mul_of_one_le_right (show 0≤ Y by linarith) hz]⟩

theorem dimensions (h : Stage D R t Y U G z M L) (hz : z≤ G) :
    M^2 ≤ paints Y z ∧ M*L^2 ≤ bands Y z ∧ bands Y z*L ≤ M*paints Y z := by
  have hu := h.u
  have hy := h.y
  have hz1 := h.one
  obtain ⟨h1,_,h2,h3,_⟩ := paint_box hy hz1
  have h4 : (M:ℝ)^2 ≤ paints Y z := by
    calc
      _ ≤ (2*U*z)^2 := by gcongr;exact h.mhi
      _ = 4*(U^2*z)*z := by ring
      _ ≤ 10^13*(U^2*U)*z := by gcongr;norm_num;exact hz.trans h.gU
      _ = 10^13*U^3*z := by ring
      _ ≤ 10^13*Y*z := by gcongr;exact h.fit
      _ ≤ _ := h1
  have h5 : (M:ℝ)*(L:ℝ)^2 ≤ bands Y z := by
    calc
      _ ≤ 2*U*z*(2*U)^2 := by gcongr;exact h.mhi;exact h.lhi
      _ = 8*U^3*z := by ring
      _ ≤ 10^12*Y*z^2 := by
        gcongr
        · norm_num
        · exact h.fit
        · exact le_self_pow₀ hz1 (by decide)
      _ ≤ _ := h2
  have h6 : (bands Y z:ℝ)*L ≤ (M:ℝ)*paints Y z := by
    calc
      _ ≤ 2*10^12*Y*z^2*(2*U) := by gcongr;exact h.lhi
      _ = U*z*(4*10^12*Y*z) := by ring
      _ ≤ U*z*(10^13*Y*z) := by gcongr;norm_num
      _ ≤ _ := mul_le_mul h.mlo h1 (by positivity) (by positivity)
  exact ⟨by exact_mod_cast h4,by exact_mod_cast h5,by exact_mod_cast h6⟩

theorem depths (h : Stage D R t Y U G z M L) {X : Rider} (hx : Mark D R X) :
    Y ≤ depth (depthScale t M L) X ∧ depth (depthScale t M L) X ≤ bands Y z := by
  have hu := h.u
  have hy := h.y
  have hz := h.one
  have ht := h.freq
  have hm : (0:ℝ)< M := (show 0< U*z by positivity).trans_le h.mlo
  obtain ⟨hl,hh⟩ := h.level hx
  have hℓ : 0< Real.sqrt X.level := lt_of_lt_of_le (by positivity) hl
  have hZ := (paint_box hy hz).2.2.1
  unfold depth depthScale
  rw [div_div,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · calc
      _ ≤ Y*(2*U*z*(8*Y/z)^3) := by gcongr;exact h.mhi
      _ = 1024*U*Y^4/z^2 := by field_simp;ring
      _ ≤ 1024*U*Y^4 := div_le_self (by positivity) (one_le_pow₀ hz)
      _ ≤ 8*U*(t*U) := by
        exact (show 1024*U*Y^4 ≤ 8*U*(512*Y^4) by
          linarith [show 0≤ U*Y^4 by positivity]).trans
            (mul_le_mul_of_nonneg_left h.low (by positivity))
      _ = 8*U^2*t := by ring
      _ ≤ _ := by gcongr;exact h.llo
  · calc
      _ ≤ 8*(2*U)^2*t := by gcongr;exact h.lhi
      _ = 32*U*(t*U) := by ring
      _ ≤ 32*U*(10^7*Y^4) := mul_le_mul_of_nonneg_left h.high (by positivity)
      _ ≤ 10^12*Y*z^2*(U*z*(Y/(8*z))^3) := by
        field_simp
        norm_num
      _ ≤ _ := by gcongr;exact h.mlo

theorem tail (h : Stage D R t Y U G z M L) (hzg : z≤ G) {X : Rider} (hx : Mark D R X) :
    128*t*(L:ℝ)^4/((Real.sqrt X.level)^7*(M:ℝ)^3) ≤ 10^18/G := by
  have hu := h.u
  have hy := h.y
  have hg := h.size
  have hz := h.one
  have ht := h.freq
  have hm : (0:ℝ)< M := (show 0< U*z by positivity).trans_le h.mlo
  have hL := (h.level hx).1
  have hℓ : 0< Real.sqrt X.level := lt_of_lt_of_le (by positivity) hL
  have hgY : G*z^4≤ Y := by
    calc
      _ ≤ G*G^4 := by gcongr
      _ = G^5 := by ring
      _ ≤ G^(3*3) := by exact pow_le_pow_right₀ hg (by decide)
      _ = U^3 := by rw [h.cube,pow_mul]
      _ ≤ _ := h.fit
  calc
    _ ≤ 128*t*(2*U)^4/((Y/(8*z))^7*(U*z)^3) := by gcongr;exact h.lhi;exact h.mlo
    _ = (128*2^4*8^7)*(t*U)*z^4/Y^7 := by field_simp
    _ ≤ (128*2^4*8^7)*(10^7*Y^4)*z^4/Y^7 := by gcongr _ * ?_ * _ / _;exact h.high
    _ = (128*2^4*8^7*10^7)*z^4/Y^3 := by field_simp
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,mul_comm (z^4)]
      have h3 := hgY.trans (le_self_pow₀ hy (by decide : (3:ℕ)≠0))
      gcongr;norm_num

end Stage
end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- RiderCost3 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


namespace Rider
def berth (Y U G : ℝ) (W : ℕ) := 10^30*(1+Real.log W)*(Y^2*U^2/G)
def dues (W k : ℕ) := 10^30*(1+Real.log W)*Real.exp 160*(cropRate (border W))^(k+2)+10^22

namespace Stage
variable {D R t Y U G z : ℝ} {M L W : ℕ}

theorem log_budget (hW : (1:ℝ)≤ W) {C : ℕ} (hM : 1≤ M) (hC : 16≤ C)
    (hm : (M:ℝ) ≤ 2*(W:ℝ)^2) (hc : (C:ℝ) ≤ 2*10^13*(W:ℝ)^2) :
    0 ≤ rayLogs M C ∧ rayLogs M C ≤ 10^14*(1+Real.log W) := by
  have hw0 : (0:ℝ)< W := by linarith
  have h1 : (1:ℝ)≤ C := by exact_mod_cast (by omega : 1≤ C)
  have h2 : (1:ℝ)≤ M := by exact_mod_cast hM
  have h3 : (1:ℝ)≤ 2*(2*(M:ℝ))^2 :=
    one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) h2))
  have h4 : 2*(2*(M:ℝ))^2 ≤ 32*(W:ℝ)^4 := by
    calc
      _ ≤ 2*(2*(2*(W:ℝ)^2))^2 := by gcongr
      _ = _ := by ring
  have h5 := Real.log_le_log (zero_lt_one.trans_le h1) hc
  have h6 := Real.log_le_log (zero_lt_one.trans_le h3) h4
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at h5
  rw [Real.log_mul (show (32:ℝ)≠0 by norm_num) (by positivity),Real.log_pow (W:ℝ)] at h6
  norm_num only [Nat.cast_ofNat] at h5 h6
  unfold rayLogs rayLog
  push_cast
  constructor
  · linarith [Real.log_nonneg h1,Real.log_nonneg h3]
  · linarith [Real.log_nonneg hW,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)< 20000000000000),
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)< 32)]

theorem cost (h : Stage D R t Y U G z M L) (hz : z≤ G) (hw : Y≤ W) :
    freight D R M L (paints Y z) (bands Y z) ≤ (berth Y U G W)^4 := by
  have hu := h.u
  have hy := h.y
  have hg := h.size
  have hz1 := h.one
  have hd := h.base
  have hW := hy.trans hw
  have hl := Real.log_nonneg hW
  have h1 := (h.uY.trans hw)
  have h2 := (hz.trans h.gU).trans h1
  have h3 : (M:ℝ)≤ 2*(W:ℝ)^2 := h.mhi.trans (by rw [sq,←mul_assoc];gcongr)
  have h4 : 1≤ M := by
    exact_mod_cast (one_le_mul_of_one_le_of_one_le hu hz1).trans h.mlo
  obtain ⟨_,hc,_,hb,hc1,_⟩ := paint_box hy hz1
  have h5 : (paints Y z:ℝ) ≤ 2*10^13*(W:ℝ)^2 := hc.trans (by rw [sq,←mul_assoc (2*10^13)];gcongr)
  obtain ⟨hx,hx'⟩ := log_budget hW h4 hc1 h3 h5
  have hs : D*R^2=Y^2/z^2 := (eq_div_iff (by positivity)).mpr h.square
  have h6 : z^2*G^4≤ U^2 := by
    rw [h.cube]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hz 2)
      (show 0≤ G^4 by positivity)).trans (by ring_nf;exact le_rfl)
  have h7 : Y^8*U^6*z^2 ≤ (Y^2*U^2/G)^4 := by
    rw [div_pow,le_div_iff₀ (by positivity)]
    calc
      _ = Y^8*U^6*(z^2*G^4) := by ring
      _ ≤ Y^8*U^6*U^2 := by gcongr
      _ = _ := by ring
  unfold freight
  rw [hs]
  calc
    _ ≤ 10^25*(Y^2/z^2)^3*(2*U*z)^5*(2*U)*(2*10^13*Y*z)*(2*10^12*Y*z^2)*
          (10^14*(1+Real.log W))^4 := by gcongr;exact h.mhi;exact h.lhi
    _ = (10^25*2^8*10^25*(10^14)^4)*(1+Real.log W)^4*(Y^8*U^6*z^2) := by
          field_simp
    _ ≤ ((10:ℝ)^30)^4*(1+Real.log W)^4*(Y^2*U^2/G)^4 := by gcongr;norm_num
    _ = _ := by unfold berth;rw [mul_pow,mul_pow]

theorem mass (h : Stage D R t Y U G z M L) :
    1188*D*R^2*(M:ℝ)*L*(10^18/G) ≤ 10^22*(Y^2*U^2/G) := by
  have hg := h.size
  have hu := h.u
  have hz := h.one
  have ht := h.total.trans (div_le_self (by positivity) hz)
  calc
    _ ≤ 4752*Y^2*U^2*(10^18/G) := by gcongr
    _ = (4752*10^18)*(Y^2*U^2/G) := by ring
    _ ≤ _ := by gcongr;norm_num

end Stage
end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- RiderPacket -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


namespace Rider
variable {Q σ : ℤ} {P : Finset Ray} {D H R t Y U G z : ℝ} {M L j W r k : ℕ}

theorem Trail.focus (g : Trail Q D H P) (hi : (σ,j) ∈ P.image (index Q))
    (hj : 2 ≤ shell j) (h : Stage D (shell j) t Y U G z M L) (hz : z≤ G) :
    Focus (team Q P σ j) σ D (shell j) (depthScale t M L) Y (paints Y z) (bands Y z) := by
  obtain ⟨_,_,_,_,hc,hb,hfc⟩ := Stage.paint_box h.y h.one
  have ht := h.freq
  have hl := h.short hz
  refine ⟨g.fleet σ j,(g.bounds hi).1,by unfold depthScale;positivity,?_,?_,?_,
    hl.1,hl.2,h.slim,hfc,by omega,hb⟩
  · intro X hX
    exact (h.depths (g.group hX).2).1
  · intro X hX
    exact (h.depths (g.group hX).2).2
  · intro X hX
    obtain ⟨hs,hm⟩ := g.group hX
    have hq : 2≤ X.q := by exact_mod_cast hj.trans hm.qlo
    have hbp : 0< X.b := by exact_mod_cast hm.bpos (shell_pos j) (by linarith [g.hD])
    exact (hs.lean_box hq hbp).2.2

theorem dues_le (W k : ℕ) (hw : (1:ℝ)≤ W) : 4752≤ dues W k := by
  have hc := zero_lt_one.trans_le (cropRate_one (border W))
  have hl := Real.log_nonneg hw
  unfold dues
  exact (show (4752:ℝ)≤ 10^22 by norm_num).trans (le_add_of_nonneg_left (by positivity))

theorem Trail.shell_bound (g : Trail Q D H P) (hi : (σ,j) ∈ P.image (index Q))
    (h : Scale Q D H t Y U G) (hp : Polygon P W r k)
    (hy : Y≤ W) (hh : H≤ W) (a : ℝ) :
    ‖∑ p ∈ route Q P σ j,tone t a p‖ ≤ dues W k*(Y^2*U^2/G) := by
  let z := (Q:ℝ)/shell j
  have hR := shell_pos j
  have hq := (g.bounds hi).2
  have s := h.stage hR hq
  have hW := s.y.trans hy
  have hg := h.size
  have hlo := Real.log_nonneg hW
  by_cases hz : G≤ z
  · have hdu := dues_le W k hW
    exact (g.loose hi t a).trans ((s.long hz).trans (by
      rw [show 4752*Y^2*U^2/G = 4752*(Y^2*U^2/G) by ring]
      exact mul_le_mul_of_nonneg_right hdu (by positivity)))
  have hj : 2≤ shell j := by
    by_cases hj : j=0
    · have he : z=(Q:ℝ) := by simp [z,hj,shell]
      exact False.elim (hz (by rw [he];exact h.gq))
    exact le_self_pow₀ (by norm_num) hj
  have hz' := (lt_of_not_ge hz).le
  have hf := g.focus hi hj s hz'
  obtain ⟨hm,hz0,hs⟩ := s.dimensions hz'
  have hc := (Stage.paint_box s.y s.one).2.2.2.2.1
  have hb : 0 ≤ berth Y U G W := by unfold berth;positivity
  have he : 0 ≤ 10^18/G := by positivity
  have hmain := g.direct hi hj hp (h.slim.trans hy) hh rfl rfl hf hm hz0 hc hs hb
    (s.cost hz' hy) he (fun _ hx => s.tail hz' (g.group hx).2) h.freq a
  exact hmain.trans ((add_le_add le_rfl s.mass).trans (by unfold berth dues;ring_nf;exact le_rfl))

theorem Trail.packet (g : Trail Q D H P) (h : Scale Q D H t Y U G) (hp : Polygon P W r k)
    (hy : Y≤ W) (hh : H≤ W) (a : ℝ) :
    ‖∑ p ∈ P,tone t a p‖ ≤ 2*((Q.toNat.log2:ℝ)+1)*dues W k*(D*H^2/G) := by
  have hg := h.size
  have hd := dues_le W k ((h.base.trans h.slim).trans hy)
  have hd0 : 0< dues W k := by linarith
  have he : D*H^2=Y^2*U^2 := by rw [h.width,mul_pow,←mul_assoc,h.square]
  rw [he,mul_assoc (2*_)]
  exact g.total (by positivity) (fun σ j hi => g.shell_bound hi h hp hy hh a)

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
