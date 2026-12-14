import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.FareyThermal

/-!
The actual stationary arc: d a² k ≤ 4 N n ≤ d b² k, k = r mod 4.
The six boundary inequalities include both endpoints and arbitrary
prefixes. Abel summation in both coordinates absorbs n^(1/4) k^(-3/4)
and the exact radial scale. No maximum over n replaces the signed sum.
-/

/- RiderPolygon2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


namespace Rider
open scoped Classical

def denN (s : Sector) : ℕ := if s=2 ∨ s=4 then 4 else 1

theorem denN_eq (s : Sector) : (denN s:ℝ)=den s := by simp [denN,den]

def arcMask (s : Sector) (N a b r n k : ℕ) :=
  denN s*a^2*k ≤ 4*N*n ∧ 4*N*n ≤ denN s*b^2*k ∧ k % 4=r

def rayOf (p : ℕ × ℕ) : Ray := (p.1,p.2)

theorem rayOf_inj : Function.Injective rayOf := by
  intro p q h
  simp only [rayOf,Prod.mk.injEq,Int.ofNat_inj] at h
  exact Prod.ext h.1 h.2

def stencil (s : Sector) (N a b r : ℕ) (S K : Finset ℕ) : Finset Ray :=
  ((S ×ˢ K).filter (fun p => arcMask s N a b r p.1 p.2)).image rayOf

def ink (s : Sector) (N a b r n k : ℕ) :=
  if arcMask s N a b r n k then tone (speed s N) (shift s) (rayOf (n,k)) else 0

theorem ink_sum (s : Sector) (N a b r : ℕ) (S K : Finset ℕ) :
    (∑ p ∈ stencil s N a b r S K,tone (speed s N) (shift s) p) =
      ∑ n ∈ S,∑ k ∈ K,ink s N a b r n k := by
  rw [stencil,sum_image rayOf_inj.injOn,sum_filter,sum_product]
  rfl

variable {s : Sector} {N a b n H J r k l u v W : ℕ}

theorem stencil_mem {p : Ray} :
    p ∈ stencil s N a b r (Icc H u) (Icc l v) ↔
      (H≤ p.1 ∧ p.1≤ u ∧ l≤ p.2 ∧ p.2≤ v ∧
        ((denN s*a^2:ℕ):ℤ)*p.2 ≤ ((4*N:ℕ):ℤ)*p.1 ∧
        ((4*N:ℕ):ℤ)*p.1 ≤ ((denN s*b^2:ℕ):ℤ)*p.2) ∧ p.2.toNat % 4=r := by
  constructor
  · intro hp
    obtain ⟨⟨n,k⟩,h,rfl⟩ := mem_image.mp hp
    obtain ⟨hh,h1,h2,h3⟩ := mem_filter.mp h
    obtain ⟨hn,hk⟩ := mem_product.mp hh
    simp only [mem_Icc] at hn hk
    simp only [rayOf,Int.toNat_natCast]
    exact ⟨⟨by exact_mod_cast hn.1,by exact_mod_cast hn.2,by exact_mod_cast hk.1,
      by exact_mod_cast hk.2,by exact_mod_cast h1,by exact_mod_cast h2⟩,h3⟩
  · rintro ⟨⟨h1,h2,h3,h4,h5,h6⟩,h7⟩
    have hu : (p.1.toNat:ℤ)=p.1 := Int.toNat_of_nonneg (by omega)
    have hv : (p.2.toNat:ℤ)=p.2 := Int.toNat_of_nonneg (by omega)
    rw [←hu,←hv] at h5 h6
    refine mem_image.mpr ⟨(p.1.toNat,p.2.toNat),mem_filter.mpr ⟨mem_product.mpr ?_,
      ?_⟩,Prod.ext hu hv⟩
    · simp only [mem_Icc];omega
    · exact ⟨by exact_mod_cast h5,by exact_mod_cast h6,h7⟩

set_option maxHeartbeats 650000 in
theorem stencil_polygon (hr : r< 4)
    (hw : 1≤ W) (h1 : H≤ W) (h2 : u≤ W) (h3 : l≤ W) (h4 : v≤ W)
    (ha : denN s*a^2≤ W) (hb : denN s*b^2≤ W) (hc : 4*N≤ W) :
    Polygon (stencil s N a b r (Icc H u) (Icc l v)) W r 6 := by
  let A : Fin 6 → ℤ := ![1,-1,0,0,(4*N:ℕ),-((4*N:ℕ):ℤ)]
  let B : Fin 6 → ℤ := ![0,0,1,-1,-((denN s*a^2:ℕ):ℤ),(denN s*b^2:ℕ)]
  let T : Fin 6 → ℤ := ![-(H:ℤ),u,-(l:ℤ),v,0,0]
  refine ⟨hr,A,B,T,?_,?_⟩
  · intro i
    have ha' : (denN s:ℤ)*(a:ℤ)^2≤ W := by exact_mod_cast ha
    have hb' : (denN s:ℤ)*(b:ℤ)^2≤ W := by exact_mod_cast hb
    fin_cases i <;> norm_num [A,B,T] <;> omega
  · intro p
    rw [stencil_mem]
    refine and_congr_left fun _ => ?_
    constructor
    · rintro ⟨h5,h6,h7,h8,h9,h10⟩ i
      fin_cases i <;> norm_num [A,B,T] at * <;> linarith
    · intro h
      have h5 := h 0
      have h6 := h 1
      have h7 := h 2
      have h8 := h 3
      have h9 := h 4
      have h10 := h 5
      norm_num [A,B,T] at h5 h6 h7 h8 h9 h10 ⊢
      refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

def basement (N a H : ℕ) := ⌈aspect N a*H/4⌉₊
def rooftop (N H : ℕ) := 8*H*N
def canvas (N : ℕ) := 16*N^3

theorem Slice.limits (g : Slice N a b H J) :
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

theorem Slice.polygon (g : Slice N a b H J) (s : Sector) (hr : r< 4)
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

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- RiderCone3 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


namespace Rider
open scoped Classical
variable {s : Sector} {N a b n H J r k u v : ℕ} {Y U G : ℝ} {Q : ℤ}

theorem arcMask.inequalities :
    arcMask s N a b r n k ↔ (a:ℝ)^2*k ≤ 4*amper s N n ∧
      4*amper s N n ≤ (b:ℝ)^2*k ∧ k % 4=r := by
  have hd := zero_lt_one.trans_le (den_bounds s).1
  have h1 : denN s*a^2*k ≤ 4*N*n ↔ den s*(a:ℝ)^2*k ≤ 4*(N:ℝ)*n := by
    rw [←denN_eq]
    exact_mod_cast Iff.rfl
  have h2 : 4*N*n ≤ denN s*b^2*k ↔ 4*(N:ℝ)*n ≤ den s*(b:ℝ)^2*k := by
    rw [←denN_eq]
    exact_mod_cast Iff.rfl
  rw [arcMask,h1,h2,amper,←mul_div_assoc,le_div_iff₀ hd,div_le_iff₀ hd]
  constructor <;> rintro ⟨l,u,h⟩ <;> exact ⟨by linarith,by linarith,h⟩

theorem Slice.rates (g : Slice N a b H J) (hm : arcMask s N a b r n k) :
    rate s N n a ≤ k ∧ (k:ℝ) ≤ 4*rate s N n a := by
  obtain ⟨h1,h2,_⟩ := arcMask.inequalities.mp hm
  have ha := g.sizes.2.1
  have hb : (b:ℝ) ≤ 2*a := by exact_mod_cast g.double
  have hb' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb 2)
    (show 0≤(k:ℝ) by positivity)
  rw [rate,div_le_iff₀ (by positivity),←mul_div_assoc,le_div_iff₀ (by positivity)]
  exact ⟨by linarith,by linarith⟩

theorem Slice.ratio (_g : Slice N a b H J) (s : Sector) (n : ℕ) :
    rate s N n a = aspect N a*n/den s := by
  unfold rate aspect amper;ring

theorem Slice.cone (g : Slice N a b H J) (hn : n ∈ Icc H J)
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

theorem Slice.crate_range (g : Slice N a b H J) (hn : n ∈ Icc H J)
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

def fareTax (N : ℕ) := 2*((Nat.log 2 N:ℝ)+1)*dues (canvas N) 6

theorem fareTax_one (hN : 2≤ N) : 1≤ fareTax N := by
  have hw : (1:ℝ)≤ canvas N := by
    exact_mod_cast (show 1≤ canvas N by unfold canvas;have h := Nat.le_self_pow (by decide : (3:ℕ)≠0) N;omega)
  exact one_le_mul_of_one_le_of_one_le (by linarith [show 0≤(Nat.log 2 N:ℝ) by positivity])
    (by linarith [dues_le (canvas N) 6 hw])

theorem Slice.ink_bound (g : Slice N a b H J)
    (hs : Scale Q (aspect N a) H (speed s N) Y U G)
    (hy : Y≤ N) (hr : r< 4) (hu : u≤ J) (hv : v≤ rooftop N H) :
    ‖∑ n ∈ Icc H u, ∑ k ∈ Icc (basement N a H) v, ink s N a b r n k‖ ≤
      fareTax N*(aspect N a*(H:ℝ)^2/G) := by
  have hq0 : (0:ℝ)< Q := by exact_mod_cast (show 0< Q by linarith [hs.q])
  have hq : (Q:ℝ)≤ H := hs.width.symm ▸ le_mul_of_one_le_right hq0.le hs.u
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
  refine (htr.packet hs (g.polygon s hr hu hv) hY hh' (shift s)).trans ?_
  unfold fareTax
  have h0 := hs.size
  have h1 : 0< dues (canvas N) 6 := by linarith [dues_le (canvas N) 6 hw]
  gcongr

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- RiderWeight2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


namespace Rider

theorem lower_front {l : ℕ} (hl : 1≤ l) (r v : ℕ) :
    front (Icc l r) v = Icc l (min r (v-1)) := by
  ext i
  simp only [front,mem_filter,mem_Icc,le_min_iff];omega

theorem front_decreasing {f : ℕ → ℂ} {l r : ℕ} {B C : ℝ}
    (hl : 1≤ l) (hB : 0≤ B) (h : ∀ v≤ r, ‖∑ i ∈ Icc l v,f i‖ ≤ B)
    (w : ℕ → ℝ) (hC : 0≤ C) (hw : ∀ i ∈ Icc l r,0≤ w i ∧ w i≤ C)
    (hm : ∀ i ∈ Icc l r,∀ j ∈ Icc l r,i≤ j → w j≤ w i) :
    ‖∑ i ∈ Icc l r,(w i:ℂ)*f i‖ ≤ C*B := by
  refine weighted_front f hB _ (h r le_rfl) ?_ w C hC hw hm
  exact fun v => by rw [lower_front hl];exact h _ (min_le_left _ _)

theorem front_increasing {f : ℕ → ℂ} {l r : ℕ} {B C : ℝ}
    (hl : 1≤ l) (hB : 0≤ B) (h : ∀ v≤ r, ‖∑ i ∈ Icc l v,f i‖ ≤ B)
    (w : ℕ → ℝ) (hC : 0≤ C) (hw : ∀ i ∈ Icc l r,0≤ w i ∧ w i≤ C)
    (hm : Monotone w) :
    ‖∑ i ∈ Icc l r,(w i:ℂ)*f i‖ ≤ 2*C*B := by
  have hb := front_decreasing hl hB h (fun i => C-w i) hC
    (fun i hi => ⟨sub_nonneg.mpr (hw i hi).2,sub_le_self _ (hw i hi).1⟩)
    (fun _ _ _ _ hij => sub_le_sub le_rfl (hm hij))
  have he : ∑ i ∈ Icc l r,(w i:ℂ)*f i =
      C*(∑ i ∈ Icc l r,f i) - ∑ i ∈ Icc l r,((C-w i:ℝ):ℂ)*f i := by
    rw [mul_sum,←sum_sub_distrib]
    refine sum_congr rfl fun _ _ => ?_
    push_cast;ring
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hC]
  exact (add_le_add (mul_le_mul_of_nonneg_left (h r le_rfl) hC) hb).trans_eq (by ring)

def quart (n : ℕ) := (n:ℝ)^((1:ℝ)/4)

theorem quart_mono : Monotone quart :=
  fun _ _ h => Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by norm_num)

theorem quart_pow (n : ℕ) : (quart n)^4=n := by
  rw [quart,←Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem radial_nonnegative (s : Sector) (N k : ℕ) : 0≤ radScale s N k := by
  have hd := zero_lt_one.trans_le (den_bounds s).1
  unfold radScale;positivity

theorem radial_decreasing (s : Sector) (N : ℕ) {i j : ℕ} (hi : 1 ≤ i) (hij : i≤ j) :
    radScale s N j ≤ radScale s N i := by
  have hd := zero_lt_one.trans_le (den_bounds s).1
  unfold radScale
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hij) (by norm_num))

theorem radial_sep (s : Sector) (N : ℕ) {n k : ℕ} (hn : 1≤ n) (hk : 1≤ k) :
    n*radScale s N (n*k)=quart n*radScale s N k := by
  have hd := zero_lt_one.trans_le (den_bounds s).1
  have hn' := radial_nonnegative s N (n*k)
  have hk' := radial_nonnegative s N k
  have hq : 0≤ quart n := by unfold quart;positivity
  apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : (4:ℕ)≠0)).mp
  rw [mul_pow,mul_pow,quart_pow,rad_scale_id _ (by positivity),rad_scale_id _ (by positivity)]
  push_cast
  field_simp

variable {N a b H J : ℕ}

theorem Slice.radial_limit (g : Slice N a b H J) (s : Sector) :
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


def loaded (s : Sector) (N a b r H n : ℕ) : ℂ :=
  (quart n:ℂ) * ∑ k ∈ Icc (basement N a H) (rooftop N H),
    (radScale s N k:ℂ)*ink s N a b r n k

set_option maxRecDepth 3000 in
theorem Slice.weighted (g : Slice N a b H J) (h : Wide N a H)
    (s : Sector) {r : ℕ} (hr : r< 4) :
    ‖∑ n ∈ Icc H J, loaded s N a b r H n‖ ≤ 32*fareTax N*H*markV N := by
  obtain ⟨Q,Y,U,G,hs,hy,hg⟩ := (g.board h s).deploy
  rw [(ruler_props g.number).2.2.2.1] at hy
  change Real.sqrt (load N a H) ≤ markV N*G at hg
  let K := Icc (basement N a H) (rooftop N H)
  let C := radScale s N (basement N a H)
  let B := fareTax N*(aspect N a*(H:ℝ)^2/G)
  have hg0 := zero_lt_one.trans_le hs.size
  have hD := hs.base
  have hf := fareTax_one g.number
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
    _ = 2*fareTax N*(quart (2*H)*radScale s N (basement N a H)*(aspect N a*H^2))/G :=
      by unfold B C;ring
    _ ≤ 2*fareTax N*(16*H*Real.sqrt (load N a H))/G := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (g.radial_limit s)
        (by positivity)) hg0.le
    _ ≤ 2*fareTax N*(16*H*(markV N*G))/G := by gcongr
    _ = _ := by field_simp;ring

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
