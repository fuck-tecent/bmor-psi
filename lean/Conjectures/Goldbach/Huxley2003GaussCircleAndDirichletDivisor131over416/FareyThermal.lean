import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.FareyNarrow

/-!
Automatic scale selection for each hot dyadic packet.
Every integer endpoint in Icc H J is live with rate ≥ 16 in the wide
case. The precise saving is sqrt(H N / a) ≤ N^(12/37) G with G=(H/Q)^(1/3).
No exceptional integer or sector is discarded.
-/

/- RiderBoard3 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


namespace Rider

structure Board (D H P T t : ℝ) : Prop where
  base : 4096 ≤ T
  flat : 1≤ D
  thin : D≤ T^44
  warm : T^239≤ P
  cool : P≤ T^250
  area : H * Real.sqrt D * T^185=P
  low : T^185/2≤ t
  high : t≤ T^185

variable {D H P T t : ℝ}

set_option maxRecDepth 4000 in
theorem Board.downsize (h : Board D H P T t) :
    ∃ Q : ℤ,16≤ Q ∧ T^46≤ Q*Real.sqrt D ∧ Q*Real.sqrt D≤ T^50 ∧
      (8*(Q*Real.sqrt D))^5≤ P ∧ P≤(16*(Q*Real.sqrt D))^5 := by
  have ht : 1≤ T := by linarith [h.base]
  have hd := h.flat
  have hD : 0< D := by linarith
  have hs := Real.sqrt_pos_of_pos hD
  have hs' : Real.sqrt D≤ T^22 := Real.sqrt_le_iff.mpr ⟨by positivity,h.thin.trans_eq (by ring)⟩
  have hp : 0< P := lt_of_lt_of_le (by positivity) h.warm
  let x := P^((5:ℕ):ℝ)⁻¹
  have hx : 0< x := by unfold x;positivity
  have h5 : x^5=P := Real.rpow_inv_natCast_pow hp.le (by decide)
  have h1 : T^47 ≤ x := by
    apply le_of_pow_le_pow_left₀ (by decide : 5≠(0:ℕ)) hx.le
    rw [h5,←pow_mul];exact (pow_le_pow_right₀ ht (by decide : 47*5≤ 239)).trans h.warm
  have h2 : x≤ T^50 := by
    apply le_of_pow_le_pow_left₀ (by decide : 5≠(0:ℕ)) (by positivity)
    rw [h5,←pow_mul];exact h.cool
  let Q := ⌊x/(8*Real.sqrt D)⌋
  have h3 : (Q:ℝ)*(8*Real.sqrt D) ≤ x := (le_div_iff₀ (by positivity)).mp (Int.floor_le _)
  have h4 : x < ((Q:ℝ)+1)*(8*Real.sqrt D) := (div_lt_iff₀ (by positivity)).mp
    (Int.lt_floor_add_one _)
  have h6 : 136*Real.sqrt D ≤ x := by
    exact (mul_le_mul (by linarith [h.base] : (136:ℝ)≤ T) hs' hs.le
      (by positivity)).trans ((show T*T^22=T^23 by ring).le.trans
        ((pow_le_pow_right₀ ht (by decide : 23≤ 47)).trans h1))
  have h7 : (16:ℝ) ≤ Q := by apply le_of_mul_le_mul_right _ hs;linarith
  have h8 : x ≤ 16*(Q*Real.sqrt D) := by linarith [mul_le_mul_of_nonneg_right h7 hs.le]
  have h9 : 8*(Q*Real.sqrt D)≤ x := by linarith
  refine ⟨Q,by exact_mod_cast h7,?_,?_,(pow_le_pow_left₀ (by positivity) h9 5).trans_eq h5,
    h5.ge.trans (pow_le_pow_left₀ hx.le h8 5)⟩
  · have h10 : 16*T^46≤ x :=
      (mul_le_mul_of_nonneg_right (by linarith [h.base] : (16:ℝ)≤ T)
        (show 0≤ T^46 by positivity)).trans ((show T*T^46=T^47 by ring).le.trans h1)
    linarith
  · linarith

set_option maxRecDepth 4000 in
theorem Board.fit (h : Board D H P T t) {Y U : ℝ}
    (hy : 0< Y) (hu : 0≤ U) (ha : U*Y*T^185=P) (hy' : Y≤ T^50) (hP : P≤(16*Y)^5) :
    U^3≤ Y := by
  have ht : 1≤ T := by linarith [h.base]
  have ht0 : 0< T := by linarith
  have h1 : 16^15 ≤ T^5 :=
    (show (16:ℝ)^15=4096^5 by norm_num).le.trans (pow_le_pow_left₀ (by norm_num) h.base 5)
  have h2 : 16^15*Y^11 ≤ (T^185)^3 := by
    calc
      _ ≤ T^5*(T^50)^11 := mul_le_mul h1 (pow_le_pow_left₀ hy.le hy' 11) (by positivity) (by positivity)
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ (show 0< Y^3*(T^185)^3 by positivity)
  calc
    _ = (U*Y*T^185)^3 := by ring
    _ ≤ ((16*Y)^5)^3 := pow_le_pow_left₀ (by positivity) (ha.le.trans hP) 3
    _ = (16^15*Y^11)*Y^4 := by ring
    _ ≤ (T^185)^3*Y^4 := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

set_option maxRecDepth 4000 in
theorem Board.gain (h : Board D H P T t) {Y U G : ℝ} (hy : 0< Y) (hg : 0< G)
    (hu : U=G^3) (ha : U*Y*T^185=P) (hy' : Y≤ T^50) :
    Real.sqrt P≤ T^120*G := by
  have ht : 1≤ T := by linarith [h.base]
  have hp : 0< P := lt_of_lt_of_le (by positivity) h.warm
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  apply le_of_pow_le_pow_left₀ (by decide : 3≠(0:ℕ)) (by positivity)
  calc
    _ = (U*Y*T^185)^2 * P := by rw [ha];ring
    _ = U^2*T^370*Y^2*P := by ring
    _ ≤ U^2*T^370*(T^50)^2*T^250 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.le hy' 2) (by positivity))
        h.cool hp.le (by positivity)
    _ = _ := by rw [hu];ring

set_option maxRecDepth 4000 in
theorem Board.deploy (h : Board D H P T t) :
    ∃ (Q : ℤ) (Y U G : ℝ), Scale Q D H t Y U G ∧ Y≤ T^370 ∧ Real.sqrt P≤ T^120*G := by
  have ht : 1≤ T := by linarith [h.base]
  have hd := h.flat
  have hD : 0< D := by linarith
  have hs := Real.sqrt_pos_of_pos hD
  obtain ⟨Q,hq,hy1,hy2,hP,hP'⟩ := h.downsize
  let Y := Q*Real.sqrt D
  let U := H/Q
  let G := U^((3:ℕ):ℝ)⁻¹
  have hq0 : (0:ℝ)< Q := by exact_mod_cast (show 0< Q by omega)
  have hy : 0< Y := by unfold Y;positivity
  have hu : U*Y*T^185=P := by
    unfold U Y
    rw [←h.area];field_simp
  have h1 : 1≤ U := by
    apply le_of_mul_le_mul_right _ (show 0< Y*T^185 by positivity)
    calc
      _ ≤ T^50*T^185 := by rw [one_mul];exact mul_le_mul_of_nonneg_right hy2 (by positivity)
      _ = T^235 := by ring
      _ ≤ T^239 := pow_le_pow_right₀ ht (by decide)
      _ ≤ P := h.warm
      _ = _ := by rw [←mul_assoc,hu]
  have h2 : 1≤ G := Real.one_le_rpow h1 (by positivity)
  have h3 : U=G^3 := (Real.rpow_inv_natCast_pow (by linarith : 0≤ U) (by decide)).symm
  have h4 := h.fit hy (by linarith) hu hy2 hP'
  have h5 := h.gain hy (zero_lt_one.trans_le h2) h3 hu hy2
  have h6 : D≤ Y := h.thin.trans ((pow_le_pow_right₀ ht (by decide : 44≤ 46)).trans hy1)
  refine ⟨Q,Y,U,G,⟨hq,h.flat,h6,h2,h3,h4,?_,?_,?_,?_,?_⟩,
    hy2.trans (pow_le_pow_right₀ ht (by decide)),h5⟩
  · unfold U;field_simp
  · unfold Y;rw [mul_pow,Real.sq_sqrt hD.le,mul_comm]
  · exact (by positivity : 0≤ T^185/2).trans h.low
  · apply le_of_mul_le_mul_right _ hy
    change (8*Y)^5≤ P at hP
    have hh := mul_le_mul_of_nonneg_right h.low (show 0≤ U*Y by positivity)
    linarith [show 0≤ Y^5 by positivity]
  · apply le_of_mul_le_mul_right _ hy
    change P≤(16*Y)^5 at hP'
    have hh := mul_le_mul_of_nonneg_right h.high (show 0≤ U*Y by positivity)
    linarith [show 0≤ Y^5 by positivity]

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- RiderSlice -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


namespace Rider

def aspect (N a : ℕ) := (N:ℝ)/(a:ℝ)^2
def load (N a H : ℕ) := (H:ℝ)*N/a
def speed (s : Sector) (N : ℕ) := Real.sqrt ((N:ℝ)/den s)

structure Slice (N a b H J : ℕ) : Prop where
  number : 2≤ N
  left : 2≤ a
  order : a≤ b
  double : b≤ 2*a
  cap : b≤ N.sqrt
  first : 1≤ H
  nonempty : H≤ J
  last : J≤ 2*H
  cutoff : (J:ℝ) ≤ a/markV N

structure Wide (N a H : ℕ) : Prop where
  big : 4096≤ ruler N
  thick : (ruler N)^163≤ a
  high : (a:ℝ)*(ruler N)^240 ≤ 2*H*N

variable {N a b n H J : ℕ}

set_option maxRecDepth 4000 in
theorem Slice.squares (g : Slice N a b H J) : (a:ℝ)^2≤ N ∧ (b:ℝ)^2≤ N :=
  ⟨by exact_mod_cast ((Nat.pow_le_pow_left (g.order.trans g.cap) 2).trans (Nat.sqrt_le' _)),
   by exact_mod_cast ((Nat.pow_le_pow_left g.cap 2).trans (Nat.sqrt_le' _))⟩

set_option maxRecDepth 4000 in
theorem Slice.sizes (g : Slice N a b H J) :
    0<(N:ℝ) ∧ 0<(a:ℝ) ∧ 0<(H:ℝ) ∧ J≤ a ∧ a≤ N ∧
      1≤ aspect N a ∧ aspect N a≤ N ∧ 0< load N a H := by
  obtain ⟨_,h1,h2,_⟩ := ruler_props g.number
  have hN : (0:ℝ)< N := by exact_mod_cast (show 0< N by linarith [g.number])
  have ha : (1:ℝ)≤ a := by exact_mod_cast (show 1≤ a by linarith [g.left])
  have ha0 : (0:ℝ)< a := by linarith
  have hH : (0:ℝ)< H := by exact_mod_cast (show 0< H from g.first)
  exact ⟨hN,ha0,hH,by exact_mod_cast g.cutoff.trans (div_le_self ha0.le (h1.trans h2)),
    g.order.trans (g.cap.trans (Nat.sqrt_le_self _)),
    (one_le_div (by positivity)).mpr g.squares.1,div_le_self hN.le (one_le_pow₀ ha),
    by unfold load;positivity⟩

set_option maxRecDepth 4000 in
theorem Slice.temper (g : Slice N a b H J) (h : Wide N a H) :
    (ruler N)^239 ≤ load N a H ∧ load N a H ≤ (ruler N)^250 := by
  obtain ⟨ht,_,_,he,_⟩ := ruler_props g.number
  obtain ⟨hN,ha,hH,_,_,_,_,_⟩ := g.sizes
  unfold load
  constructor
  · apply (le_div_iff₀ ha).mpr
    have hl : 2*(ruler N)^239 ≤ (ruler N)^240 := by
      exact (mul_le_mul_of_nonneg_right (by linarith [h.big] : 2≤ ruler N)
        (by positivity : 0≤(ruler N)^239)).trans_eq (by ring)
    linarith only [h.high,mul_le_mul_of_nonneg_right hl ha.le]
  · apply (div_le_iff₀ ha).mpr
    have hv : 0< markV N := by unfold markV;positivity
    have hh := (le_div_iff₀ hv).mp ((Nat.cast_le.mpr g.nonempty).trans g.cutoff)
    apply le_of_mul_le_mul_right _ hv
    calc
      _ = (H:ℝ)*markV N*N := by ring
      _ ≤ a*(N:ℝ) := mul_le_mul_of_nonneg_right hh hN.le
      _ = _ := by unfold markV;rw [←he];ring

set_option maxRecDepth 4000 in
theorem Slice.board (g : Slice N a b H J) (h : Wide N a H) (s : Sector) :
    Board (aspect N a) H (load N a H) (ruler N) (speed s N) := by
  obtain ⟨ht,_,_,he,hs,_⟩ := ruler_props g.number
  obtain ⟨hN,ha,hH,_,_,hd,_,_⟩ := g.sizes
  obtain ⟨h1,h2⟩ := g.temper h
  obtain ⟨hd1,hd4⟩ := den_bounds s
  have hd0 := zero_lt_one.trans_le hd1
  refine ⟨h.big,hd,?_,h1,h2,?_,?_,?_⟩
  · unfold aspect
    rw [div_le_iff₀ (by positivity)]
    calc
      _ = (ruler N)^44*((ruler N)^163)^2 := by rw [←he];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h.thick 2) (by positivity)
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

set_option maxRecDepth 4000 in
theorem Slice.hot (g : Slice N a b H J) (h : Wide N a H) (s : Sector) (hn : H≤ n) :
    (a:ℝ)*((ruler N)^117)^2 < amper s N n := by
  have ht : 1≤ ruler N := by linarith [h.big]
  obtain ⟨hN,ha,hH,_⟩ := g.sizes
  have h1 := (g.temper h).1
  unfold load at h1
  have h2 := (le_div_iff₀ ha).mp h1
  have h3 : 4*((ruler N)^117)^2 < (ruler N)^239 := by
    calc
      _ < ruler N*((ruler N)^117)^2 := mul_lt_mul_of_pos_right
        (by linarith [h.big]) (by positivity)
      _ = (ruler N)^235 := by ring
      _ ≤ _ := pow_le_pow_right₀ ht (by decide)
  have hd0 := zero_lt_one.trans_le (den_bounds s).1
  unfold amper
  rw [lt_div_iff₀ hd0]
  calc
    _ ≤ a*((ruler N)^117)^2*4 := mul_le_mul_of_nonneg_left (den_bounds s).2 (by positivity)
    _ = 4*((ruler N)^117)^2*a := by ring
    _ < (ruler N)^239*a := mul_lt_mul_of_pos_right h3 ha
    _ ≤ (H:ℝ)*N := h2
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hN.le

set_option maxRecDepth 4000 in
theorem Slice.active (g : Slice N a b H J) (h : Wide N a H) (s : Sector)
    (hn : n ∈ Icc H J) :
    n ∈ live s N a (cut N a) ∧ 16≤ rate s N n a := by
  obtain ⟨ht,hu,hv,_,hs,_,h117,_⟩ := ruler_props g.number
  obtain ⟨_,ha,_,_⟩ := g.sizes
  obtain ⟨hl,hr⟩ := mem_Icc.mp hn
  have hh := g.hot h s hl
  have h1 : (n:ℝ)≤ a/U N := ((Nat.cast_le.mpr hr).trans g.cutoff).trans
    (div_le_div_of_nonneg_left ha.le (zero_lt_one.trans_le hu) hv)
  have h2 : (a:ℝ)≤(ruler N)^185 := (Real.le_sqrt_of_sq_le g.squares.1).trans hs.ge
  refine ⟨mem_live.mpr ⟨⟨g.first.trans hl,Nat.le_floor h1⟩,?_,?_⟩,?_⟩
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans hu) h117 2) ha.le) hh
  · change (U N)^6 < (a:ℝ)^2*amper s N n
    calc
      _ ≤ ((ruler N)^117)^6 := pow_le_pow_left₀ (zero_le_one.trans hu) h117 6
      _ = ((ruler N)^117)^4*((ruler N)^117)^2 := by ring
      _ ≤ (ruler N)^(163*3)*((ruler N)^117)^2 := mul_le_mul_of_nonneg_right
        (by rw [←pow_mul];exact pow_le_pow_right₀ ht (by decide)) (by positivity)
      _ ≤ (a:ℝ)^3*((ruler N)^117)^2 := mul_le_mul_of_nonneg_right
        (by rw [pow_mul];exact pow_le_pow_left₀ (by positivity) h.thick 3) (by positivity)
      _ = (a:ℝ)^2*(a*((ruler N)^117)^2) := by ring
      _ < _ := mul_lt_mul_of_pos_left hh (by positivity)
  · unfold rate
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = (a:ℝ)*(16*a) := by ring
      _ ≤ (a:ℝ)*(ruler N*(ruler N)^185) := mul_le_mul_of_nonneg_left
        (mul_le_mul (by linarith [h.big]) h2 ha.le (by positivity)) ha.le
      _ = (a:ℝ)*(ruler N)^186 := by ring
      _ ≤ (a:ℝ)*((ruler N)^117)^2 := mul_le_mul_of_nonneg_left
        (by rw [←pow_mul];exact pow_le_pow_right₀ ht (by decide)) ha.le
      _ ≤ _ := hh.le

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
