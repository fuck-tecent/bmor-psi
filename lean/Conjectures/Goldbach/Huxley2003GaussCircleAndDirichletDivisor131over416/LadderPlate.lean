import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.LadderScale

/-!
Dyadic frequency plate. For H > T^85 and H N/a ≥ 8 T^524 the live
condition follows from the frequency cap together with n ≥ H:
a ≥ T^347 and a^2 n N ≥ T^1611, strictly larger than 4 T^1572.
This deals in particular with the little overlap where a^3 alone would
not force live membership. All other shells are estimated by flank_freq.
-/

/- LadderActive -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Rider

namespace Extreme


structure Plate (N a b H J : ℕ) : Prop where
  number : 2≤ N
  left : 2≤ a
  order : a≤ b
  double : b≤ 2*a
  cap : b≤ N.sqrt
  first : 1≤ H
  nonempty : H≤ J
  last : J≤ 2*H
  cutoff : (J:ℝ) ≤ a/notch N

structure Firm (N a H : ℕ) : Prop where
  big : 10^100≤ slat N
  tall : (slat N)^85≤ H
  high : 16*(a:ℝ)*(slat N)^524 ≤ 2*H*N

variable {N a b n H J : ℕ}

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem Plate.squares (g : Plate N a b H J) : (a:ℝ)^2≤ N ∧ (b:ℝ)^2≤ N :=
  ⟨by exact_mod_cast ((Nat.pow_le_pow_left (g.order.trans g.cap) 2).trans (Nat.sqrt_le' _)),
   by exact_mod_cast ((Nat.pow_le_pow_left g.cap 2).trans (Nat.sqrt_le' _))⟩

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem Plate.sizes (g : Plate N a b H J) :
    0<(N:ℝ) ∧ 0<(a:ℝ) ∧ 0<(H:ℝ) ∧ J≤ a ∧ a≤ N ∧
      1≤ aspect N a ∧ aspect N a≤ N ∧ 0< load N a H := by
  obtain ⟨_,h1,h2,_⟩ := slat_props g.number
  have hN : (0:ℝ)< N := by exact_mod_cast (show 0< N by linarith [g.number])
  have ha : (1:ℝ)≤ a := by exact_mod_cast (show 1≤ a by linarith [g.left])
  have ha0 : (0:ℝ)< a := by linarith
  have hH : (0:ℝ)< H := by exact_mod_cast (show 0< H from g.first)
  exact ⟨hN,ha0,hH,by exact_mod_cast g.cutoff.trans (div_le_self ha0.le (h1.trans h2)),
    g.order.trans (g.cap.trans (Nat.sqrt_le_self _)),
    (one_le_div (by positivity)).mpr g.squares.1,div_le_self hN.le (one_le_pow₀ ha),
    by unfold load;positivity⟩

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem Plate.temper (g : Plate N a b H J) (h : Firm N a H) :
    (slat N)^524 ≤ load N a H ∧ load N a H ≤ (slat N)^570 := by
  obtain ⟨ht,_,_,he,_⟩ := slat_props g.number
  obtain ⟨hN,ha,hH,_,_,_,_,_⟩ := g.sizes
  unfold load
  constructor
  · apply (le_div_iff₀ ha).mpr
    have hh := h.high
    have hn : 0≤(a:ℝ)*(slat N)^524 := by positivity
    linarith only [hh,hn]
  · apply (div_le_iff₀ ha).mpr
    have hv : 0< notch N := by unfold notch;positivity
    have hh := (le_div_iff₀ hv).mp ((Nat.cast_le.mpr g.nonempty).trans g.cutoff)
    apply le_of_mul_le_mul_right _ hv
    calc
      _ = (H:ℝ)*notch N*N := by ring
      _ ≤ a*(N:ℝ) := mul_le_mul_of_nonneg_right hh hN.le
      _ = _ := by unfold notch;rw [←he];ring

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem Plate.thick (g : Plate N a b H J) (h : Firm N a H) :
    (slat N)^347≤ a := by
  have ht := (slat_props g.number).1
  have hv : 0< notch N := by unfold notch;positivity
  exact (by unfold notch;ring : (slat N)^347=(slat N)^85*notch N).le.trans
    ((mul_le_mul_of_nonneg_right (h.tall.trans (Nat.cast_le.mpr g.nonempty)) hv.le).trans
      ((le_div_iff₀ hv).mp g.cutoff))

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem Plate.board (g : Plate N a b H J) (h : Firm N a H) (s : Sector) :
    Gauge (aspect N a) H (load N a H) (slat N) (speed s N) := by
  obtain ⟨ht,_,_,he,hs,_⟩ := slat_props g.number
  obtain ⟨hN,ha,hH,_,_,hd,_,_⟩ := g.sizes
  obtain ⟨h1,h2⟩ := g.temper h
  obtain ⟨hd1,hd4⟩ := den_bounds s
  have hd0 := zero_lt_one.trans_le hd1
  refine ⟨h.big,hd,h.tall,h1,h2,?_,?_,?_⟩
  · unfold aspect load
    rw [hs,Real.sqrt_div hN.le,Real.sqrt_sq ha.le]
    have hsq := Real.sq_sqrt hN.le
    field_simp
    rw [hsq]
  · unfold speed
    apply Real.le_sqrt_of_sq_le
    rw [hs,div_pow,Real.sq_sqrt hN.le]
    exact div_le_div_of_nonneg_left hN.le hd0 (by norm_num;exact hd4)
  · rw [hs];exact Real.sqrt_le_sqrt (div_le_self hN.le hd1)

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem Plate.hot (g : Plate N a b H J) (h : Firm N a H) (s : Sector) (hn : H≤ n) :
    (a:ℝ)*((slat N)^262)^2 < amper s N n := by

  obtain ⟨hN,ha,hH,_⟩ := g.sizes
  have ht : 1≤ slat N := (slat_props g.number).1
  have hd0 := zero_lt_one.trans_le (den_bounds s).1
  have hp : 0<(a:ℝ)*(slat N)^524 := by positivity
  unfold amper
  rw [lt_div_iff₀ hd0]
  calc
    _ ≤ a*((slat N)^262)^2*4 := mul_le_mul_of_nonneg_left (den_bounds s).2 (by positivity)
    _ = 4*((slat N)^524)*a := by ring
    _ < (H:ℝ)*N := by linarith only [hp,h.high]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hN.le

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem Plate.active (g : Plate N a b H J) (h : Firm N a H) (s : Sector)
    (hn : n ∈ Icc H J) :
    n ∈ live s N a (cut N a) ∧ 16≤ rate s N n a := by
  obtain ⟨ht,hu,hv,_,hs,_,h262,_⟩ := slat_props g.number
  obtain ⟨_,ha,_,_⟩ := g.sizes
  obtain ⟨hl,hr⟩ := mem_Icc.mp hn
  have hh := g.hot h s hl
  have h1 : (n:ℝ)≤ a/U N := ((Nat.cast_le.mpr hr).trans g.cutoff).trans
    (div_le_div_of_nonneg_left ha.le (zero_lt_one.trans_le hu) hv)
  have h2 : (a:ℝ)≤(slat N)^416 := (Real.le_sqrt_of_sq_le g.squares.1).trans hs.ge
  refine ⟨mem_live.mpr ⟨⟨g.first.trans hl,Nat.le_floor h1⟩,?_,?_⟩,?_⟩
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans hu) h262 2) ha.le) hh

  · change (U N)^6 < (a:ℝ)^2*amper s N n
    have hd := zero_lt_one.trans_le (den_bounds s).1
    unfold amper
    rw [←mul_div_assoc,lt_div_iff₀ hd]
    calc
      _ ≤ ((slat N)^262)^6*4 := mul_le_mul
        (pow_le_pow_left₀ (by positivity) h262 6) (den_bounds s).2 hd.le (by positivity)
      _ < ((slat N)^262)^6*(slat N)^39 := mul_lt_mul_of_pos_left
        (by have := le_self_pow₀ ht (by decide : (39:ℕ)≠0);linarith only [this,h.big]) (by positivity)
      _ = ((slat N)^347)^2*((slat N)^85*(slat N)^832) := by ring
      _ ≤ _ := by
        rw [(slat_props g.number).2.2.2.1]
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) (g.thick h) 2)
          (mul_le_mul_of_nonneg_right (h.tall.trans (by exact_mod_cast hl)) (by positivity))
          (by positivity) (by positivity)
  · unfold rate
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = (a:ℝ)*(16*a) := by ring
      _ ≤ (a:ℝ)*(slat N*(slat N)^416) := mul_le_mul_of_nonneg_left
        (mul_le_mul (by linarith [h.big]) h2 ha.le (by positivity)) ha.le
      _ = (a:ℝ)*(slat N)^417 := by ring
      _ ≤ (a:ℝ)*((slat N)^262)^2 := mul_le_mul_of_nonneg_left
        (by rw [←pow_mul];exact pow_le_pow_right₀ ht (by decide)) ha.le
      _ ≤ _ := hh.le


end Extreme

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- LadderWeight2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Rider

namespace Extreme


open scoped Classical
variable {s : Sector} {N a b n H J r k u v p : ℕ} {Y G : ℝ} {Q : ℤ}

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem Plate.limits (g : Plate N a b H J) :
    1≤ basement N a H ∧ basement N a H≤ rooftop N H ∧ rooftop N H≤ canvas N ∧
    4*N≤ canvas N ∧ N≤ canvas N := by
  obtain ⟨hN,_,hH,hJ,ha,hd,hd',_⟩ := g.sizes
  have h1 : 1≤ N := by linarith [g.number]
  have hn := g.nonempty.trans (hJ.trans ha)
  have h2 : N^2 ≤ N^3 := Nat.pow_le_pow_right h1 (by decide)
  have h3 : N≤ N^3 := Nat.le_self_pow (by decide) _
  have h4 : 4*N≤ canvas N := by unfold canvas;omega
  refine ⟨Nat.ceil_pos.mpr (by positivity),Nat.ceil_le.mpr ?_,?_,h4,by omega⟩
  · unfold rooftop
    push_cast
    linarith [mul_le_mul_of_nonneg_right hd' hH.le,show 0≤(H:ℝ)*N by positivity]
  · unfold rooftop canvas
    have h5 := Nat.mul_le_mul_right N hn
    rw [←sq] at h5
    rw [mul_assoc];omega

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem Plate.polygon (g : Plate N a b H J) (s : Sector) (hr : r< 4)
    (hu : u≤ J) (hv : v≤ rooftop N H) :
    Polygon (stencil s N a b r (Icc H u) (Icc (basement N a H) v)) (canvas N) r 6 := by
  obtain ⟨_,_,_,hJ,ha,_⟩ := g.sizes
  obtain ⟨_,h2,h3,h4,h5⟩ := g.limits
  have h6 : denN s≤ 4 := by unfold denN;split <;> decide
  have h7 : b^2≤ N := (Nat.pow_le_pow_left g.cap 2).trans (Nat.sqrt_le' _)
  exact stencil_polygon hr (by linarith [g.number]) (g.nonempty.trans (hJ.trans (ha.trans h5)))
    (hu.trans (hJ.trans (ha.trans h5))) (h2.trans h3) (hv.trans h3)
    ((Nat.mul_le_mul h6 ((Nat.pow_le_pow_left g.order 2).trans h7)).trans h4)
    ((Nat.mul_le_mul h6 h7).trans h4) h4
set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem Plate.rates (g : Plate N a b H J) (hm : arcMask s N a b r n k) :
    rate s N n a ≤ k ∧ (k:ℝ) ≤ 4*rate s N n a := by
  obtain ⟨h1,h2,_⟩ := arcMask.inequalities.mp hm
  have ha := g.sizes.2.1
  have hb : (b:ℝ) ≤ 2*a := by exact_mod_cast g.double
  have hb' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb 2)
    (show 0≤(k:ℝ) by positivity)
  rw [rate,div_le_iff₀ (by positivity),←mul_div_assoc,le_div_iff₀ (by positivity)]
  exact ⟨by linarith,by linarith⟩

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem Plate.ratio (_g : Plate N a b H J) (s : Sector) (n : ℕ) :
    rate s N n a = aspect N a*n/den s := by
  unfold rate aspect amper;ring

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem Plate.cone (g : Plate N a b H J) (hn : n ∈ Icc H J)
    (hm : arcMask s N a b r n k) : Cone (aspect N a) H (rayOf (n,k)) := by
  obtain ⟨h1,h2⟩ := g.rates hm
  rw [g.ratio] at h1 h2
  obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
  obtain ⟨hd1,hd4⟩ := den_bounds s
  have hd := g.sizes.2.2.2.2.2.1
  simp only [rayOf]
  refine ⟨by change (H:ℝ)≤((n:ℤ):ℝ);exact_mod_cast hn1,by change ((n:ℤ):ℝ) ≤ 2*H;exact_mod_cast hn2.trans g.last,?_,?_⟩
  · push_cast
    exact (div_le_div_of_nonneg_left (by positivity) (by linarith) hd4).trans h1
  · push_cast
    exact h2.trans ((mul_le_mul_of_nonneg_left (div_le_self (by positivity) hd1)
      (by norm_num : (0:ℝ)≤ 4)).trans_eq (by ring))

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem Plate.crate_range (g : Plate N a b H J) (hn : n ∈ Icc H J)
    (hm : arcMask s N a b r n k) :
    k ∈ Icc (basement N a H) (rooftop N H) := by
  have hc := g.cone hn hm
  have h1 := hc.bot
  have h2 := hc.top
  simp only [rayOf,Int.cast_natCast] at h1 h2
  have h3 : (n:ℝ)≤ 2*H := by exact_mod_cast (mem_Icc.mp hn).2.trans g.last
  have h4 : (H:ℝ)≤ n := by exact_mod_cast (mem_Icc.mp hn).1
  obtain ⟨_,_,_,_,_,hd,hd',_⟩ := g.sizes
  refine mem_Icc.mpr ⟨Nat.ceil_le.mpr (le_trans ?_ h1),?_⟩
  · gcongr
  · have h5 : (k:ℝ) ≤ 8*(H:ℝ)*N := h2.trans ((show 4*aspect N a*n ≤ 4*(N:ℝ)*(2*H)
      by gcongr).trans_eq (by ring))
    unfold rooftop
    exact_mod_cast h5

def rigTax (N : ℕ) := 2*((Nat.log 2 N:ℝ)+1)*(((canvas N).log2:ℝ)+2)*tax (canvas N) 7

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem rigTax_one (hN : 2≤ N) : 1≤ rigTax N := by
  have hw : (1:ℝ)≤ canvas N := by
    exact_mod_cast (show 1≤ canvas N by unfold canvas;have h := Nat.le_self_pow (by decide : (3:ℕ)≠0) N;omega)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by linarith [show 0≤(Nat.log 2 N:ℝ) by positivity])
      (by linarith [show 0≤((canvas N).log2:ℝ) by positivity]))
    (by linarith [tax_le (canvas N) 7 hw])

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem Plate.ink_bound (g : Plate N a b H J)
    (hs : Rig Q (aspect N a) H (speed s N) Y G)
    (hy : Y≤ N) (hr : r< 4) (hu : u≤ J) (hv : v≤ rooftop N H) :
    ‖∑ n ∈ Icc H u, ∑ k ∈ Icc (basement N a H) v, ink s N a b r n k‖ ≤
      rigTax N*(aspect N a*(H:ℝ)^2/(G^115)) := by
  have hq0 : (0:ℝ)< Q := by exact_mod_cast (show 0< Q by linarith [hs.q])
  have hq : (Q:ℝ)≤ H := hs.width.symm ▸ le_mul_of_one_le_right hq0.le hs.unit_height
  have hq' : Q≤ H := by exact_mod_cast hq
  obtain ⟨_,_,_,hj,ha,hd,_,_⟩ := g.sizes
  have hh := g.nonempty.trans (hj.trans ha)
  have hw : (1:ℝ)≤ canvas N :=
    by exact_mod_cast ((show 1≤ N by linarith [g.number]).trans g.limits.2.2.2.2)
  have hh' : (H:ℝ)≤ canvas N := by exact_mod_cast hh.trans g.limits.2.2.2.2
  have hY : Y≤ canvas N := hy.trans (by exact_mod_cast g.limits.2.2.2.2)
  have htr : Trail Q (aspect N a) H (stencil s N a b r (Icc H u) (Icc (basement N a H) v)) := by
    refine ⟨hs.q,hs.base,hq,?_⟩
    intro p hp
    obtain ⟨⟨n,k⟩,hpn,rfl⟩ := mem_image.mp hp
    obtain ⟨hp',hm⟩ := mem_filter.mp hpn
    obtain ⟨hn,_⟩ := mem_product.mp hp'
    exact g.cone (Icc_subset_Icc_right hu hn) hm
  have hlog : (Q.toNat.log2:ℝ) ≤ Nat.log 2 N := by
    rw [Nat.log2_eq_log_two]
    exact_mod_cast (Nat.log_mono_right (by omega : Q.toNat≤ N) (b:=2))
  rw [←ink_sum]
  refine (switch_packet htr hs (g.polygon s hr hu hv) hY hh'
    (g.sizes.2.2.2.2.2.2.1.trans (by exact_mod_cast g.limits.2.2.2.2)) (shift s)).trans ?_
  unfold rigTax
  have h0 := hs.size
  have h1 : 0< tax (canvas N) 7 := by linarith [tax_le (canvas N) 7 hw]
  gcongr
set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem Plate.radial_limit (g : Plate N a b H J) (s : Sector) :
    quart (2*H)*radScale s N (basement N a H)*(aspect N a*H^2) ≤
      16*H*Real.sqrt (load N a H) := by
  obtain ⟨hN,ha,hH,_,_,hd,_,hp⟩ := g.sizes
  obtain ⟨hk,_⟩ := g.limits
  have he : (load N a H)^2=(H:ℝ)^2*N*aspect N a := by
    unfold load aspect;ring
  have hn := radial_nonnegative s N (basement N a H)
  have hq : 0≤ quart (2*H) := by unfold quart;positivity
  have hw : aspect N a*H/4 ≤ basement N a H := Nat.le_ceil _
  apply le_of_pow_le_pow_left₀ (by decide : 4≠(0:ℕ)) (by positivity)
  rw [mul_pow,mul_pow,quart_pow,rad_scale_id _ hk,mul_pow (16*(H:ℝ)),
    show (Real.sqrt (load N a H))^4=((Real.sqrt (load N a H))^2)^2 by ring,Real.sq_sqrt hp.le,he]
  push_cast
  have hb := zero_lt_one.trans_le (den_bounds s).1
  calc
    _ ≤ 2*(H:ℝ)*(64*N/(1*(aspect N a*H/4)^3))*(aspect N a*H^2)^4 := by
      have hd' := (den_bounds s).1
      gcongr
    _ = 8192*(H:ℝ)^6*N*(aspect N a) := by field_simp;norm_num
    _ ≤ 16^4*(H:ℝ)^6*N*(aspect N a) := by gcongr;norm_num
    _ = _ := by ring


set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem Plate.weighted (g : Plate N a b H J) (h : Firm N a H)
    (s : Sector) {r : ℕ} (hr : r< 4) :
    ‖∑ n ∈ Icc H J, loaded s N a b r H n‖ ≤ 64*rigTax N*H*notch N := by
  obtain ⟨Q,Y,G,hs,hy,hg⟩ := (g.board h s).deploy
  rw [(slat_props g.number).2.2.2.1] at hy
  change Real.sqrt (load N a H) ≤ 2*notch N*(G^115) at hg
  let K := Icc (basement N a H) (rooftop N H)
  let C := radScale s N (basement N a H)
  let B := rigTax N*(aspect N a*(H:ℝ)^2/(G^115))
  have hgp := hs.one
  have hg0 := zero_lt_one.trans_le hs.size
  have hD := hs.base
  have hf := rigTax_one g.number
  have hB : 0≤ B := by unfold B;positivity
  have hC : 0≤ C := radial_nonnegative _ _ _
  have hk := g.limits.1
  have h1 (v : ℕ) (hv : v≤ J) :
      ‖∑ n ∈ Icc H v,∑ k ∈ K,(radScale s N k:ℂ)*ink s N a b r n k‖ ≤ C*B := by
    rw [sum_comm]
    simp_rw [←mul_sum]
    refine front_decreasing hk hB ?_ _ hC ?_ ?_
    · intro w hw
      rw [sum_comm]
      exact g.ink_bound hs hy hr hv hw
    · exact fun k hkm => ⟨radial_nonnegative _ _ _,radial_decreasing s N hk (mem_Icc.mp hkm).1⟩
    · exact fun _ hi _ _ hij => radial_decreasing s N (hk.trans (mem_Icc.mp hi).1) hij
  have h2 : 0≤ quart (2*H) := by unfold quart;positivity
  have h3 := front_increasing g.first (mul_nonneg hC hB) h1 quart h2
    (fun i hi => ⟨by unfold quart;positivity,quart_mono ((mem_Icc.mp hi).2.trans g.last)⟩) quart_mono
  refine h3.trans ?_
  calc
    _ = 2*rigTax N*(quart (2*H)*radScale s N (basement N a H)*(aspect N a*H^2))/(G^115) :=
      by unfold B C;ring
    _ ≤ 2*rigTax N*(16*H*Real.sqrt (load N a H))/(G^115) := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (g.radial_limit s)
        (by positivity)) hg0.le
    _ ≤ 2*rigTax N*(16*H*(2*notch N*(G^115)))/(G^115) := by gcongr
    _ = _ := by field_simp;ring
set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem Plate.payout_mem (g : Plate N a b H J)
    (hR : 16≤ rate s N n a) (hr : r< 4) :
    p ∈ payout s N a b n r ↔ arcMask s N a b r n (4*p+r) := by
  rw [payout,arch_mem]
  constructor
  · rintro ⟨⟨⟨hp,_⟩,_⟩,h⟩
    exact (credit s N n p r hp hr).mp h
  · intro hm
    obtain ⟨h1,h2⟩ := g.rates hm
    have h3 : 16≤ 4*p+r := by exact_mod_cast hR.trans h1
    have hp : 1≤ p := by omega
    have h4 : ((4*p+r:ℕ):ℝ)=4*((p:ℝ)+grid 4 r) := by unfold grid;push_cast;ring
    have hw : 0≤ grid 4 r := by unfold grid;positivity
    exact ⟨⟨⟨hp,Nat.le_floor (by linarith)⟩,by linarith,by linarith⟩,
      (credit s N n p r hp hr).mpr hm⟩

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem Plate.sum_id (g : Plate N a b H J) (hn : n ∈ Icc H J)
    (hR : 16≤ rate s N n a) (hr : r< 4) :
    rootTwist s n r*rootAction s N a b n (grid 4 r)=
      token s r*fresnel (stretch N)*loaded s N a b r H n := by
  let K := Icc (basement N a H) (rooftop N H)
  let F := fun k => token s r*fresnel (stretch N)*
    ((quart n:ℂ)*((radScale s N k:ℂ)*ink s N a b r n k))
  have he : token s r*fresnel (stretch N)*loaded s N a b r H n =
      ∑ k ∈ K with arcMask s N a b r n k,F k := by
    rw [sum_filter_of_ne]
    · unfold loaded F K
      simp_rw [mul_sum]
    · intro k hk hne
      by_contra h
      simp [F,ink,h] at hne
  rw [he,rootAction,ite_eq_left hR,dualAction]
  have ht : (∑ p ∈ harmonics (rate s N n a) (grid 4 r),
      rootTerm a b (amper s N n) (grid 4 r) (stretch N) p) =
      ∑ p ∈ payout s N a b n r, stationaryWave (amper s N n) (p+grid 4 r)
        (stretch N) (localWidth (amper s N n) (grid 4 r) p) := by
    rw [payout,arch,sum_filter];rfl
  rw [ht,mul_sum]
  refine sum_bij' (fun p _ => 4*p+r) (fun k _ => k/4) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have hm := (g.payout_mem hR hr).mp hp
    exact mem_filter.mpr ⟨g.crate_range hn hm,hm⟩
  · intro k hk
    have hm := (mem_filter.mp hk).2
    have hr' := hm.2.2
    exact (g.payout_mem hR hr).mpr (by rwa [show 4*(k/4)+r=k by omega])
  · intro p hp;omega
  · intro k hk
    have h2 := (mem_filter.mp hk).2.2.2
    omega
  · intro p hp
    have hm := (g.payout_mem hR hr).mp hp
    have h1 := g.first.trans (mem_Icc.mp hn).1
    have h2 : 1≤ p := (arch_mem.mp hp).1.1.1
    have h3 : 1≤ 4*p+r := by omega
    rw [radial_wave s h1 h2,split_twist]
    simp only [F,ink,ite_eq_left hm]
    rw [mul_comm (e _),mul_assoc,loaded_tone s N h1 h3]
    ring
set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem Plate.root_bound (g : Plate N a b H J) (h : Firm N a H) (s : Sector) :
    ‖∑ n ∈ Icc H J,rootFreq s N a b n‖ ≤ 1024*rigTax N*H*notch N := by
  have hf := rigTax_one g.number
  have hm := (slat_props g.number).2.1.trans (slat_props g.number).2.2.1
  have hh (n : ℕ) (hn : n ∈ Icc H J) :
      rootFreq s N a b n=∑ r ∈ range 4,token s r*fresnel (stretch N)*loaded s N a b r H n := by
    rw [rootFreq_eq]
    exact sum_congr rfl fun r hr => g.sum_id hn (g.active h s hn).2 (mem_range.mp hr)
  rw [sum_congr rfl hh,sum_comm]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _r ∈ range 4, 4*(64*rigTax N*H*notch N) := by
      refine sum_le_sum fun r hr => ?_
      rw [←mul_sum,norm_mul,norm_mul]
      have ht : ‖token s r‖ ≤ 1 := rootTwist_le s 0 r
      exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) ht).trans
        (fresnel_norm (Real.sqrt_nonneg _))) (g.weighted h s (mem_range.mp hr))
          (norm_nonneg _) (by norm_num)
    _ = _ := by simp only [sum_const,nsmul_eq_mul,card_range,Nat.cast_ofNat];ring

def quota (N : ℕ) := 1000000000000*rigTax N*notch N

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem quota_positive (hN : 2≤ N) : 0< quota N := by
  have hf := rigTax_one hN
  have hm := (slat_props hN).2.1.trans (slat_props hN).2.2.1
  unfold quota;positivity

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem Plate.count (g : Plate N a b H J) {f : ℕ → ℂ} {B : ℝ} (hb : 0≤ B)
    (h : ∀ n ∈ Icc H J,‖f n‖ ≤ B) :
    ‖∑ n ∈ Icc H J,f n‖ ≤ (2*H:ℝ)*B := by
  have h1 := g.last
  have h2 := g.first
  have h3 : ((Icc H J).card:ℝ) ≤ 2*H := by
    exact_mod_cast (show (Icc H J).card≤ 2*H by rw [Nat.card_Icc];omega)
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h3 hb))
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum h

set_option maxHeartbeats 650000 in
set_option maxRecDepth 7500 in
theorem Plate.block (g : Plate N a b H J) (ht : 10^100≤ slat N) (s : Sector) :
    ‖∑ n ∈ Icc H J,freq (segment s a b) (arg s N) n‖ ≤ H*quota N := by
  obtain ⟨_,hu,hv,_⟩ := slat_props g.number
  have hV := hu.trans hv
  have hf := rigTax_one g.number
  have hh : (0:ℝ)≤ H := by positivity
  have h1 := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hh hf)
    (show 0≤ notch N by positivity)
  have h2 := mul_le_mul_of_nonneg_left hv hh
  by_cases h : Firm N a H
  · have hB : ‖∑ n ∈ Icc H J, (freq (segment s a b) (arg s N) n-rootFreq s N a b n)‖ ≤
        (2*H:ℝ)*(80000*U N) := by
      refine g.count (by positivity) ?_
      exact fun n hn => freq_root_error s g.number (by linarith [g.left])
        g.order g.double g.cap (g.active h s hn).1
    rw [sum_sub_distrib] at hB
    exact (norm_le_norm_sub_add _ (∑ n ∈ Icc H J,rootFreq s N a b n)).trans
      ((add_le_add hB (g.root_bound h s)).trans
        (by unfold quota;linarith only [h1,h2,mul_nonneg hh (show 0≤ notch N by positivity)]))
  refine le_trans (g.count (B:=260000000000*notch N) (by positivity) ?_) ?_
  · intro n hn
    obtain ⟨hl,hr⟩ := mem_Icc.mp hn
    refine flank_freq s g.number g.left g.order g.double g.cap (g.first.trans hl)
      ((Nat.cast_le.mpr hr).trans g.cutoff) ?_
    by_cases ha : (H:ℝ)≤(slat N)^85
    · left
      have he := (slat_props g.number).2.2.2.1
      have hn' : (n:ℝ) ≤ 2*H := by exact_mod_cast hr.trans g.last
      exact (mul_le_mul_of_nonneg_right (hn'.trans (mul_le_mul_of_nonneg_left ha
        (by norm_num : (0:ℝ)≤ 2))) (show 0≤(N:ℝ) by positivity)).trans_eq (by rw [←he];ring)
    right
    by_contra! hc
    have hn' : (n:ℝ) ≤ 2*H := by exact_mod_cast hr.trans g.last
    exact h ⟨ht,(lt_of_not_ge ha).le,hc.le.trans (mul_le_mul_of_nonneg_right hn' (by positivity))⟩
  · unfold quota
    linarith only [h1,mul_nonneg hh (show 0≤ notch N by positivity)]

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem rig_prefix (s : Sector) {K : ℕ} (hN : 2≤ N) (ht : 10^100≤ slat N) (ha : 2≤ a)
    (hab : a≤ b) (hb : b≤ 2*a) (hcap : b≤ N.sqrt) (hk : (K:ℝ)≤ a/notch N) :
    Prefix (segment s a b) (arg s N) K (2*quota N) := by
  intro L _ hL
  refine linear_accumulate _ (quota_positive hN).le _ ?_
  intro j hj h1
  have h : Plate N a b (j/2+1) j := ⟨hN,ha,hab,hb,hcap,by omega,by omega,by omega,
    (Nat.cast_le.mpr (hj.trans hL)).trans hk⟩
  simpa only [Nat.cast_add,Nat.cast_one] using h.block ht s



end Extreme

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
