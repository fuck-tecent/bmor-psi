import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.LandreauShiu
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part002EstermannDual
import Mathlib.Data.Nat.Prime.Infinite
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part010PowerWindow
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part015OppositeHaarChord
import Conjectures.Goldbach.FareyHyperbolaRectangles

-- SignedRayDecay
section
open Real Finset
namespace YoungWu

private theorem clipped_weight (κ : ℕ) : ∃ C : ℝ,0≤C ∧ ∀ {y t : ℝ},0<y → y≤t →
    ‖hurwitzSecondWeight κ t‖≤C*min 1 (1/y) := by
  obtain ⟨C,cp,h⟩ := hurwitz_second_weight_bounded κ
  obtain ⟨D,dp,f⟩ := hurwitz_second_weight_decay κ (A:=1) le_rfl
  refine ⟨C+D,by positivity,fun {y t} yp yt => ?_⟩
  by_cases y1 : y≤1
  · rw [min_eq_left ((one_le_div yp).mpr y1),mul_one]
    exact (h (yp.trans_le yt)).trans (le_add_of_nonneg_right dp)
  · have g := f ((le_of_not_ge y1).trans yt)
    rw [min_eq_right ((div_le_one yp).mpr (le_of_not_ge y1)),one_div]
    rw [rpow_neg_one] at g
    exact g.trans (mul_le_mul (le_add_of_nonneg_left cp) (inv_anti₀ yp yt) ((inv_nonneg.mpr (yp.trans_le yt).le)) (by positivity))

private theorem radial_parity_decay (κ : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime] {v : ℕ×ℕ}, v∈hurwitzUnitRays p (p^2) →
    ‖hurwitzSecondRadialWeight p (p^2) v κ‖≤ C*(1+log p)/sqrt (hurwitzRayArea v)*min 1 ((p:ℝ)/hurwitzRayArea v) := by
  obtain ⟨C,cp,H⟩ := clipped_weight κ
  refine ⟨4*C,by positivity,?_⟩
  intro p _ v hv
  have ray := (mem_filter.mp hv).1
  obtain ⟨hp,kp,_,_⟩ := hurwitz_second_ray_facts ray
  let q := hurwitzRayArea v
  have qr : q=(v.1:ℝ)*v.2 := by dsimp [q,hurwitzRayArea];push_cast;rfl
  have qp : 0<q := by rw [qr];exact mul_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr kp)
  have pp := Nat.cast_pos (α:=ℝ).mpr (Fact.out : p.Prime).pos
  have p1 : (1:ℝ)≤p := by exact_mod_cast (Fact.out : p.Prime).one_le
  let E := min 1 ((p:ℝ)/q)
  have e0 : 0≤E := le_min zero_le_one (div_nonneg pp.le qp.le)
  let S := hurwitzSecondGcds (p^2) v
  have sub : S⊆Icc 1 (p^2) := by
    intro d hd;obtain ⟨dp,cap⟩ := (hurwitz_second_gcds_iff ray).mp hd
    exact mem_Icc.mpr ⟨dp,(show d≤d^2 by simpa only [pow_two] using Nat.le_mul_of_pos_right d dp).trans
      ((Nat.le_mul_of_pos_right _ hp).trans ((Nat.le_mul_of_pos_right _ kp).trans cap))⟩
  let f (d : ℕ) : ℂ := if (d:ZMod p)=0 then 0 else
    (((2:ℝ)/(d*sqrt ((v.1:ℝ)*v.2)):ℝ):ℂ)*hurwitzSecondWeight κ (((d^2*v.1*v.2:ℕ):ℝ)/p)
  have point (d : ℕ) (hd : d∈S) : ‖f d‖≤((2*C/sqrt q)*E)*(d:ℝ)⁻¹ := by
    have d1 := (mem_Icc.mp (sub hd)).1
    have yscale : q/(p:ℝ)≤((d^2*v.1*v.2:ℕ):ℝ)/p := by
      apply div_le_div_of_nonneg_right _ pp.le
      rw [qr,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,mul_assoc]
      exact le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (one_le_pow₀ (by exact_mod_cast d1))
    have weight := H (div_pos qp pp) yscale
    rw [one_div,inv_div] at weight
    dsimp only [f]
    split
    · rw [norm_zero];positivity
    · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),←qr]
      exact (mul_le_mul_of_nonneg_left weight (by positivity)).trans_eq (by dsimp only [E];ring)
  have hs : (∑ d∈S,(d:ℝ)⁻¹)≤1+2*log (p:ℝ) := by
    apply (sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => by positivity)).trans
    have e := harmonic_le_one_add_log (p^2)
    rw [harmonic_eq_sum_Icc,Nat.cast_pow,log_pow] at e
    push_cast at e
    exact e
  change ‖∑ d∈S,f d‖≤4*C*(1+log p)/sqrt q*E
  apply (norm_sum_le ..).trans ((sum_le_sum point).trans ?_)
  rw [←mul_sum]
  have big : 1+2*log (p:ℝ)≤2*(1+log p) := by linarith
  exact (mul_le_mul_of_nonneg_left (hs.trans big) (by positivity : 0≤2*C/sqrt q*E)).trans_eq (by ring)

theorem hurwitz_signed_ray_decay_strong : ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime] {v : ℕ×ℕ},
    v∈hurwitzUnitRays p (p^2) → ∀ s : Bool,
    ‖hurwitzSignedRayWeight p (p^2) (v,s)‖≤C*(1+log p)/sqrt (hurwitzRayArea v)*min 1 ((p:ℝ)/hurwitzRayArea v) := by
  obtain ⟨A,ap,h⟩ := radial_parity_decay 0
  obtain ⟨B,bp,j⟩ := radial_parity_decay 1
  refine ⟨A+B,by positivity,fun p _ {v} hv s => ?_⟩
  let q := hurwitzRayArea v
  have ⟨hp,kp,_,_⟩ := hurwitz_second_ray_facts (mem_filter.mp hv).1
  have qp : 0<q := Nat.cast_pos.mpr (Nat.mul_pos hp kp)
  have pp := Nat.cast_pos (α:=ℝ).mpr (Fact.out : p.Prime).pos
  have lp := log_nonneg (show (1:ℝ)≤p by exact_mod_cast (Fact.out : p.Prime).one_le)
  let r := (p:ℝ)/q
  have r0 : 0≤r := div_nonneg pp.le qp.le
  let f := (1+log p)/sqrt q*min 1 r
  have f0 : 0≤f := mul_nonneg (div_nonneg (by linarith) (sqrt_nonneg _)) (le_min zero_le_one r0)
  have major : ‖hurwitzSignedRayWeight p (p^2) (v,s)‖≤(A*f+B*f)/2 := by
    have l := h p hv
    have w := j p hv
    have db := add_le_add l w
    have eq : A*(1+log p)/sqrt q*min 1 r+B*(1+log p)/sqrt q*min 1 r=A*f+B*f := by dsimp [f];ring
    have est := db.trans_eq eq
    cases s
    · simpa only [hurwitzSignedRayWeight,Bool.false_eq_true,ite_false,norm_div,Complex.norm_ofNat] using
        div_le_div_of_nonneg_right ((norm_add_le ..).trans est) (by norm_num : (0:ℝ)≤2)
    · simpa only [hurwitzSignedRayWeight,ite_true,norm_div,Complex.norm_ofNat] using
        div_le_div_of_nonneg_right ((norm_sub_le ..).trans est) (by norm_num : (0:ℝ)≤2)
  apply major.trans
  have sh : (A*f+B*f)/2≤(A+B)*f := by nlinarith [mul_nonneg ap f0,mul_nonneg bp f0]
  exact sh.trans_eq (by dsimp only [f,r,q];ring)

theorem hurwitz_signed_ray_decay : ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime] {v : ℕ×ℕ},
    v∈hurwitzUnitRays p (p^2) → ∀ s : Bool,
    ‖hurwitzSignedRayWeight p (p^2) (v,s)‖≤C*(1+log p)/sqrt (hurwitzRayArea v)*min 1 (sqrt ((p:ℝ)/hurwitzRayArea v)) := by
  obtain ⟨C,cp,H⟩ := hurwitz_signed_ray_decay_strong
  refine ⟨C,cp,fun p _ {v} hv s => ?_⟩
  let q := hurwitzRayArea v
  have ⟨hp,kp,_,_⟩ := hurwitz_second_ray_facts (mem_filter.mp hv).1
  have qp : 0<q := Nat.cast_pos.mpr (Nat.mul_pos hp kp)
  have pp := Nat.cast_pos (α:=ℝ).mpr (Fact.out : p.Prime).pos
  have lp := log_nonneg (show (1:ℝ)≤p by exact_mod_cast (Fact.out : p.Prime).one_le)
  let r := (p:ℝ)/q
  have r0 : 0≤r := div_nonneg pp.le qp.le
  have clip : min 1 r ≤ min 1 (sqrt r) := by
    apply le_min (min_le_left ..)
    by_cases r1 : r≤1
    · rw [min_eq_right r1]
      have s1 := sqrt_le_one.mpr r1
      nlinarith [sq_sqrt r0,mul_nonneg (sub_nonneg.mpr s1) (sqrt_nonneg r)]
    · exact (min_le_left ..).trans (one_le_sqrt.mpr (le_of_not_ge r1))
  exact (H p hv s).trans (mul_le_mul_of_nonneg_left clip (by positivity))

end YoungWu
end

-- RayRectanglePacking
section
open Finset Real
namespace YoungWu
open private reduced_ne ray_congruence from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers

private theorem separated_nat {m n p : ℕ} (same : (m:ZMod p)=(n:ZMod p)) (lt : m<n) :
    m+p≤n := by
  have e := (ZMod.natCast_eq_natCast_iff' m n p).mp same
  have d : p∣n-m := (Nat.modEq_iff_dvd' lt.le).mp e
  have := Nat.le_of_dvd (by omega : 0<n-m) d
  omega

theorem hurwitz_rectangle_slope_card {p N H K : ℕ} [Fact p.Prime] (kp : 0<K)
    (S : Finset (ℕ×ℕ)) (s : Bool) (a : ZMod p)
    (geo : ∀ z∈S,z∈hurwitzUnitRays p N ∧ z.1≤2*H ∧ K≤z.2 ∧ z.2≤2*K ∧
      hurwitzSignedRayResidue p (z,s)=a) :
    (S.card:ℝ)≤1+8*(H:ℝ)*K/p := by
  have pr : 0<(p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have kr : 0<(K:ℝ) := Nat.cast_pos.mpr kp
  let X (z : ℕ×ℕ) := 4*(K:ℝ)^2*z.1/((p:ℝ)*z.2)
  let L := 8*(H:ℝ)*K/p
  let f (z : ℕ×ℕ) := ⌊X z⌋₊
  have val {z : ℕ×ℕ} (hz : z∈S) : 0≤X z ∧ X z≤L := by
    obtain ⟨_,h,k,_,_⟩ := geo z hz
    have h' : (z.1:ℝ)≤2*(H:ℝ) := by exact_mod_cast h
    have k' : (K:ℝ)≤z.2 := by exact_mod_cast k
    have zp := kr.trans_le k'
    refine ⟨div_nonneg (by positivity) (by positivity),?_⟩
    dsimp only [X,L];rw [div_le_div_iff₀ (mul_pos pr zp) pr]
    nlinarith only [mul_le_mul_of_nonneg_right h' (show 0≤4*(K:ℝ)^2*p by positivity),
      mul_le_mul_of_nonneg_right k' (show 0≤8*(H:ℝ)*K*p by positivity)]
  have order {x y : ℕ×ℕ} (hx : x∈S) (hy : y∈S) (lt : x.1*y.2<y.1*x.2) :
      X x+1≤X y := by
    obtain ⟨rx,_,kx,tx,ax⟩ := geo x hx
    obtain ⟨ry,_,ky,ty,ay⟩ := geo y hy
    have eq := ray_congruence rx ry s s (ax.trans ay.symm)
    have same : ((x.1*y.2:ℕ):ZMod p)=((y.1*x.2:ℕ):ZMod p) := by cases s <;> simpa using eq.symm
    have sep : (x.1:ℝ)*y.2+p≤(y.1:ℝ)*x.2 := by exact_mod_cast separated_nat same lt
    have xp : 0<(x.2:ℝ) := kr.trans_le (by exact_mod_cast kx)
    have yp : 0<(y.2:ℝ) := kr.trans_le (by exact_mod_cast ky)
    have xy : (x.2:ℝ)*y.2≤(2*(K:ℝ))*(2*(K:ℝ)) := mul_le_mul (by exact_mod_cast tx) (by exact_mod_cast ty) yp.le (by positivity)
    dsimp [X];rw [div_add_one (mul_ne_zero pr.ne' xp.ne'),div_le_div_iff₀ (mul_pos pr xp) (mul_pos pr yp)]
    nlinarith only [mul_le_mul_of_nonneg_left sep (show 0≤4*(K:ℝ)^2*p by positivity),
      mul_le_mul_of_nonneg_right xy (sq_nonneg (p:ℝ))]
  have inj : Set.InjOn f S := by
    intro x hx y hy eq
    by_contra ne
    have det := reduced_ne (mem_filter.mp (geo x hx).1).1 (mem_filter.mp (geo y hy).1).1 ne
    have ex := Nat.lt_floor_add_one (X x);have ey := Nat.lt_floor_add_one (X y)
    change ⌊X x⌋₊=⌊X y⌋₊ at eq
    have xx := Nat.floor_le (val hx).1;have yy := Nat.floor_le (val hy).1
    rcases lt_or_gt_of_ne det with lt|lt
    · have w:=order hx hy lt;rw [←eq] at ey;linarith
    · have w:=order hy hx lt;rw [eq] at ex;linarith
  have C := card_le_card_of_injOn (t:=range (⌊L⌋₊+1)) f (fun z hz =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (val hz).2))) inj
  rw [card_range] at C
  have cl : (S.card:ℝ)≤(⌊L⌋₊:ℝ)+1 := by exact_mod_cast C
  exact cl.trans (by linarith only [Nat.floor_le (show 0≤L by dsimp [L];positivity)])

theorem hurwitz_rectangle_collisions {p N H K A B : ℕ} [Fact p.Prime] (bp : 0<B)
    (S T : Finset (ℕ×ℕ)) (s t : Bool)
    (sh : ∀ z∈S,0<z.1 ∧ 0<z.2 ∧ z.1≤2*H ∧ z.2≤2*K)
    (th : ∀ z∈T,z∈hurwitzUnitRays p N ∧ z.1≤2*A ∧ B≤z.2 ∧ z.2≤2*B) :
    (((S×ˢT).filter fun z=>hurwitzSignedRayResidue p (z.1,s)=hurwitzSignedRayResidue p (z.2,t)).card:ℝ)≤
      4*(H:ℝ)*K*(1+8*(A:ℝ)*B/p) := by
  classical
  let c := 1+8*(A:ℝ)*B/p
  have c0 : 0≤c := by dsimp [c];positivity
  have bound (x : ℕ×ℕ) : ((T.filter fun y=>hurwitzSignedRayResidue p (x,s)=hurwitzSignedRayResidue p (y,t)).card:ℝ)≤c := by
    apply hurwitz_rectangle_slope_card bp _ t (hurwitzSignedRayResidue p (x,s))
    intro z hz;obtain ⟨hz,e⟩:=mem_filter.mp hz;obtain ⟨i,j,k,l⟩:=th z hz
    exact ⟨i,j,k,l,e.symm⟩
  have size : (S.card:ℝ)≤4*(H:ℝ)*K := by
    have S1 : S⊆Icc 1 (2*H)×ˢIcc 1 (2*K) := fun z hz => mem_product.mpr
      ⟨mem_Icc.mpr ⟨(sh z hz).1,(sh z hz).2.2.1⟩,mem_Icc.mpr ⟨(sh z hz).2.1,(sh z hz).2.2.2⟩⟩
    have e:=card_le_card S1;simp only [card_product,Nat.card_Icc,Nat.add_sub_cancel] at e
    exact_mod_cast (show S.card≤4*H*K from by nlinarith only [e])
  rw [card_eq_sum_ones, sum_filter,sum_product]
  push_cast
  calc
    _ = ∑ x∈S,((T.filter fun y=>hurwitzSignedRayResidue p (x,s)=hurwitzSignedRayResidue p (y,t)).card:ℝ) := by
      apply sum_congr rfl;intro x _;rw [card_eq_sum_ones,sum_filter];push_cast;rfl
    _ ≤ ∑ _∈S,c := sum_le_sum fun x _ => bound x
    _ = (S.card:ℝ)*c := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right size c0

end YoungWu
end

-- RayPackingBound
section
open Finset Real
namespace YoungWu

noncomputable def hurwitzPackingScale (p : ℕ) (Z : ℝ) : ℝ := sqrt (Z*(1+8*Z/p))

private theorem scale_bound {p : ℕ} {D Z W : ℝ} (zp : 0<Z) (wp : 0<W)
    (h : D≤4*Z*(1+8*W/p)) (k : D≤4*W*(1+8*Z/p)) :
    D≤4*hurwitzPackingScale p Z*hurwitzPackingScale p W := by
  let A := Z*(1+8*W/p)
  let B := W*(1+8*Z/p)
  have ap : 0≤A := by dsimp [A];positivity
  have bp : 0≤B := by dsimp [B];positivity
  have m : min A B ≤ sqrt (A*B) := by
    rw [Real.le_sqrt (le_min ap bp) (mul_nonneg ap bp),pow_two]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min ap bp) ap
  have dd : D≤4*min A B := by
    rcases le_total A B with e|e
    · rw [min_eq_left e];dsimp [A];linarith only [h]
    · rw [min_eq_right e];dsimp [B];linarith only [k]
  apply dd.trans ((mul_le_mul_of_nonneg_left m (by norm_num : (0:ℝ)≤4)).trans_eq ?_)
  rw [hurwitzPackingScale,hurwitzPackingScale,mul_assoc 4,←sqrt_mul (show 0≤Z*(1+8*Z/p) by positivity)]
  congr 2;dsimp [A,B];ring

theorem hurwitz_rectangle_packing_bound {p N H K A B : ℕ} [Fact p.Prime]
    (hp : 0<H) (kp : 0<K) (ap : 0<A) (bp : 0<B)
    (S T : Finset (ℕ×ℕ)) (s t : Bool)
    (geoS : ∀ z∈S,z∈hurwitzUnitRays p N ∧ z.1≤2*H ∧ K≤z.2 ∧ z.2≤2*K)
    (geoT : ∀ z∈T,z∈hurwitzUnitRays p N ∧ z.1≤2*A ∧ B≤z.2 ∧ z.2≤2*B)
    (U : Finset ((ℕ×ℕ)×(ℕ×ℕ)))
    (sub : ∀ z∈U,z.1∈S ∧ z.2∈T ∧ hurwitzSignedRayResidue p (z.1,s)=hurwitzSignedRayResidue p (z.2,t)) :
    (U.card:ℝ)≤4*hurwitzPackingScale p ((H:ℝ)*K)*hurwitzPackingScale p ((A:ℝ)*B) := by
  classical
  have posG {z : ℕ×ℕ} (g : z∈hurwitzUnitRays p N) : 0<z.1 ∧ 0<z.2 := by
    have e := hurwitz_second_ray_facts (mem_filter.mp g).1;exact ⟨e.1,e.2.1⟩
  have first := hurwitz_rectangle_collisions bp S T s t (fun z hz => by
    obtain ⟨g,h,_,k⟩ := geoS z hz;exact ⟨(posG g).1,(posG g).2,h,k⟩) geoT
  have next := hurwitz_rectangle_collisions kp T S t s (fun z hz => by
    obtain ⟨g,h,_,k⟩ := geoT z hz;exact ⟨(posG g).1,(posG g).2,h,k⟩) geoS
  have c1 : U⊆(S×ˢT).filter (fun z=>hurwitzSignedRayResidue p (z.1,s)=hurwitzSignedRayResidue p (z.2,t)) :=
    fun z hz => mem_filter.mpr ⟨mem_product.mpr ⟨(sub z hz).1,(sub z hz).2.1⟩,(sub z hz).2.2⟩
  have c2 := card_le_card_of_injOn (s:=U) (t:=(T×ˢS).filter fun z=>hurwitzSignedRayResidue p (z.1,t)=hurwitzSignedRayResidue p (z.2,s))
    Prod.swap (fun z hz=>mem_filter.mpr ⟨mem_product.mpr ⟨(sub z hz).2.1,(sub z hz).1⟩,(sub z hz).2.2.symm⟩) Prod.swap_injective.injOn
  apply scale_bound (mul_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr kp)) (mul_pos (Nat.cast_pos.mpr ap) (Nat.cast_pos.mpr bp))
  · exact (Nat.cast_le.mpr (card_le_card c1)).trans (first.trans_eq (by ring))
  · exact (Nat.cast_le.mpr c2).trans (next.trans_eq (by ring))

end YoungWu
end

-- RayDyadicBound
section
open Finset Real
open scoped ComplexConjugate
namespace YoungWu

private def rayLevel (z : ℕ×ℕ) := (Nat.log 2 z.1,Nat.log 2 z.2)
private def rayBase (n : ℕ) := 2^n
private theorem ray_box_level {p N : ℕ} [Fact p.Prime] {z : ℕ×ℕ} (hz : z∈hurwitzUnitRays p N) :
    let a := rayLevel z
    rayBase a.1≤z.1 ∧ z.1≤2*rayBase a.1 ∧ rayBase a.2≤z.2 ∧ z.2≤2*rayBase a.2 ∧
    a.1≤Nat.log 2 N ∧ a.2≤Nat.log 2 N := by
  obtain ⟨h,k,_,cap⟩ := hurwitz_second_ray_facts (mem_filter.mp hz).1
  have A := (Nat.lt_pow_succ_log_self (b:=2) (by decide) z.1).le
  have B := (Nat.lt_pow_succ_log_self (b:=2) (by decide) z.2).le
  rw [pow_succ,mul_comm] at A B
  exact ⟨Nat.pow_log_le_self _ h.ne',A,Nat.pow_log_le_self _ k.ne',B,
    Nat.log_mono_right (b:=2) ((Nat.le_mul_of_pos_right _ k).trans cap),Nat.log_mono_right (b:=2) ((Nat.le_mul_of_pos_left _ h).trans cap)⟩

private theorem pack_mono {p : ℕ} {Z W : ℝ} (z0 : 0≤Z) (e : Z≤W) :
    hurwitzPackingScale p Z≤hurwitzPackingScale p W := by
  have w0 := z0.trans e
  unfold hurwitzPackingScale;gcongr

noncomputable def hurwitzRayAbsoluteBucket (p N : ℕ) [Fact p.Prime] (S : Finset ((ℕ×ℕ)×(ℕ×ℕ))) : ℝ := by
  classical
  exact ∑ s : Bool,∑ t : Bool, ∑ z∈S.filter (fun z=>hurwitzSignedRayResidue p (z.1,s)=hurwitzSignedRayResidue p (z.2,t)),
    ‖hurwitzSignedRayWeight p N (z.1,s)‖*‖hurwitzSignedRayWeight p N (z.2,t)‖

theorem hurwitz_ray_bucket_le_absolute (p N : ℕ) [Fact p.Prime] (S : Finset ((ℕ×ℕ)×(ℕ×ℕ))) :
    ‖hurwitzRayBucket p N S‖≤hurwitzRayAbsoluteBucket p N S := by
  classical
  unfold hurwitzRayBucket hurwitzRayAbsoluteBucket
  apply (norm_sum_le ..).trans (sum_le_sum (fun s _=>(norm_sum_le ..).trans (sum_le_sum (fun t _=>?_))))
  exact (norm_sum_le ..).trans_eq (by simp only [norm_mul,Complex.norm_conj])

end YoungWu
end

-- LargeRayPolylog
section
open Real Finset
namespace YoungWu

private theorem physical_scale {p : ℕ} (pp : 0<(p:ℝ)) {q M : ℝ} (qp : 0<q) (mp : 0≤M) :
    M/sqrt q*min 1 (sqrt ((p:ℝ)/q)) ≤ 3*M/hurwitzPackingScale p q := by
  let e := min 1 (sqrt ((p:ℝ)/q))
  let B := 1+8*q/p
  have en : 0≤e := le_min zero_le_one (sqrt_nonneg _)
  have bp : 0<B := by dsimp [B];positivity
  have e1 : e^2≤1 := (pow_le_pow_left₀ en (min_le_left _ _) 2).trans_eq (by norm_num)
  have eq : e^2≤(p:ℝ)/q := (pow_le_pow_left₀ en (min_le_right _ _) 2).trans_eq (sq_sqrt (by positivity))
  have ep := (le_div_iff₀ qp).mp eq
  have qn : e^2*(q/p)≤1 := by rw [←mul_div_assoc,div_le_one pp];exact ep
  have s : e*sqrt B≤3 := by
    have sq : (e*sqrt B)^2≤9 := by rw [mul_pow,sq_sqrt bp.le];dsimp [B];rw [show e^2*(1+8*q/p)=e^2+8*(e^2*(q/p)) by ring];linarith only [e1,qn]
    nlinarith only [sq,sq_nonneg (e*sqrt B-3)]
  change M/sqrt q*e≤3*M/sqrt (q*B)
  rw [sqrt_mul qp.le,le_div_iff₀ (mul_pos (sqrt_pos.mpr qp) (sqrt_pos.mpr bp))]
  calc
    _ = M*(e*sqrt B) := by field_simp [(sqrt_pos.mpr qp).ne']
    _ ≤ M*3 := mul_le_mul_of_nonneg_left s mp
    _ = _ := mul_comm ..

end YoungWu
end

-- TauBoxGeometry
section
open Real Finset
namespace YoungWu

abbrev hurwitzTau (n : ℕ) : ℝ := n.divisors.card

def HurwitzTauBoxEntry (p : ℕ) (s : Bool) (U V : ℝ) (z : ℕ×ℕ) : Prop :=
  U<(z.1:ℝ) ∧ (z.1:ℝ)≤2*U ∧ V<(z.2:ℝ) ∧ (z.2:ℝ)≤2*V ∧ z.1≠z.2 ∧
    (z.2:ZMod p)=(if s then -(z.1:ZMod p) else z.1)

theorem hurwitz_tau_geometric_cases {p : ℕ} (hp : 2^32≤p) {U V : ℝ}
    (v0 : 1/2≤V) (uv : V≤U) (prod : (p:ℝ)^(13/7:ℝ)≤4*U*V) :
    (2≤U ∧ (2*U)^((1:ℝ)/4)≤U/p) ∨
    (2≤V ∧ ∀ b : ℝ,0≤b → b≤4*U → (10*V+b+2)^((1:ℝ)/16)≤V) := by
  let P := (p:ℝ)
  have big : (2:ℝ)^32≤P := by dsimp [P];exact_mod_cast hp
  have p4 : 4≤P := (by norm_num : (4:ℝ)≤2^32).trans big
  have p1 : 1≤P := by linarith
  have pp := zero_lt_one.trans_le p1
  have up : 0<U := by linarith
  have vp : 0<V := by linarith
  have two : 2≤P^(1/2:ℝ) := by
    apply (show 2=(4:ℝ)^((1:ℝ)/2) by rw [←Real.sqrt_eq_rpow];norm_num).le.trans
    exact rpow_le_rpow (by norm_num) p4 (by norm_num)
  by_cases ul : P^(3/2:ℝ)≤U
  · left
    have ul2 : 2*P≤U := by
      apply (mul_le_mul_of_nonneg_right two pp.le).trans
      calc
        _ = P^(1/2+(1:ℝ)) := by rw [Real.rpow_add pp,Real.rpow_one]
        _ ≤ U := by norm_num;exact ul
    have sq := pow_le_pow_left₀ (Real.rpow_nonneg pp.le _) ul 2
    rw [←Real.rpow_mul_natCast pp.le,show (3/2:ℝ)*(2:ℕ)=3 by norm_num,Real.rpow_ofNat] at sq
    refine ⟨by linarith,?_⟩
    apply (Real.rpow_le_rpow_iff (by positivity : 0≤(2*U)^((1:ℝ)/4)) (div_nonneg up.le pp.le) (by norm_num : 0<(4:ℝ))).mp
    rw [←rpow_mul (by positivity : 0≤2*U)];norm_num only [one_div_mul_cancel (by norm_num : (4:ℝ)≠0),rpow_one,rpow_ofNat,div_pow]
    apply (le_div_iff₀ (pow_pos pp 4)).mpr
    have cub := mul_le_mul sq ul2 (by positivity : 0≤2*P) (sq_nonneg U)
    change 2*U*P^4≤U^4
    nlinarith only [mul_le_mul_of_nonneg_right cub up.le]
  · right
    have su : U≤P^(3/2:ℝ) := le_of_not_ge ul
    have four : 4≤P^(3/28:ℝ) := by
      have base := Real.rpow_le_rpow (by norm_num : (0:ℝ)≤2^32) big (by norm_num : 0≤(3/28:ℝ))
      rw [←Real.rpow_natCast_mul (by norm_num : 0≤(2:ℝ))] at base
      exact (show 4=(2:ℝ)^(2:ℝ) by norm_num).le.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num : 1≤(2:ℝ)) (by norm_num : (2:ℝ)≤(32:ℕ)*(3/28:ℝ))).trans base)
    have vlarge : P^(1/4:ℝ)≤V := by
      have comp : 4*U*P^(1/4:ℝ)≤P^(13/7:ℝ) := by
        apply (mul_le_mul_of_nonneg_right (mul_le_mul four su up.le (by positivity)) (by positivity : 0≤P^(1/4:ℝ))).trans_eq
        rw [←rpow_add pp,←rpow_add pp];norm_num
      have h := comp.trans prod
      exact (le_of_mul_le_mul_left h (by positivity : 0<4*U))
    have root2 : 2≤P^(1/4:ℝ) := by
      apply (show 2=(2^4:ℝ)^(1/4:ℝ) by rw [←Real.rpow_natCast_mul (by norm_num : 0≤(2:ℝ))];norm_num).le.trans
      exact Real.rpow_le_rpow (by norm_num) ((by norm_num : (2:ℝ)^4≤2^32).trans big) (by norm_num)
    refine ⟨root2.trans vlarge,?_⟩
    intro b bz bu
    have u1 : 2≤U := (root2.trans vlarge).trans uv
    have x : 10*V+b+2≤16*U := by linarith
    have s : 16≤P^(5/2:ℝ) := by
      apply (show 16≤P^2 by nlinarith only [pow_le_pow_left₀ (by norm_num : 0≤(4:ℝ)) p4 2]).trans
      rw [←Real.rpow_two];exact Real.rpow_le_rpow_of_exponent_le p1 (by norm_num)
    have m : 16*U≤P^(4:ℝ) := (mul_le_mul s su up.le (by positivity)).trans_eq (by rw [←rpow_add pp];norm_num)
    apply (rpow_le_rpow (by linarith : 0≤10*V+b+2) (x.trans m) (by norm_num : 0≤(1/16:ℝ))).trans
    rw [←rpow_mul pp.le];norm_num;exact vlarge

theorem hurwitz_tau_log_major {p : ℕ} (pp : 1≤p) {X : ℝ} (xp : 0<X) (cap : X≤16*(p:ℝ)^4) :
    log X≤16*(1+log (p:ℝ)) := by
  have p1 : (1:ℝ)≤p := by exact_mod_cast pp
  have h := Real.log_le_log xp cap
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ (zero_lt_one.trans_le p1).ne'),Real.log_pow] at h
  have a := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)
  norm_num at h
  linarith [Real.log_nonneg p1]

end YoungWu
end

-- TauBoxCount
section
open Finset Real
open scoped Classical
namespace YoungWu

noncomputable def hurwitzTauBin (X : ℝ) := Ioc ⌊X⌋₊ ⌊2*X⌋₊

theorem hurwitz_tau_mem_bin {X : ℝ} {n : ℕ} (xn : X<(n:ℝ)) (nx : (n:ℝ)≤2*X) :
    n∈hurwitzTauBin X := by
  have npos : n≠0 := by rintro rfl;simp at xn nx;linarith
  exact mem_Ioc.mpr ⟨(Nat.floor_lt' npos).mpr xn,Nat.le_floor nx⟩

private theorem weight_injection {α β : Type*} [DecidableEq β] (S : Finset α) (T : Finset β)
    (g : α→β) (f : β→ℝ) (into : ∀z∈S,g z∈T) (inj : Set.InjOn g S) (pos : ∀ z∈T,0≤f z) :
    (∑ z∈S,f (g z))≤∑ b∈T,f b := by
  rw [←sum_image inj]
  exact sum_le_sum_of_subset_of_nonneg (by intro z h;obtain ⟨v,hv,rfl⟩ := mem_image.mp h;exact into _ hv) (fun z hz _ => pos z hz)

noncomputable def hurwitzTauResidue (p b : ℕ) (s : Bool) : ℕ :=
  (if s then -(b:ZMod p) else (b:ZMod p)).val

theorem hurwitz_tau_long_reindex (p : ℕ) [Fact p.Prime] (s : Bool) (U V : ℝ) (S : Finset (ℕ×ℕ))
    (ok : ∀ z∈S,HurwitzTauBoxEntry p s U V z) :
    (∑ z∈S,hurwitzTau z.1*hurwitzTau z.2)≤∑ b∈hurwitzTauBin V,
      (∑ a∈(hurwitzTauBin U).filter (fun a => a % p=hurwitzTauResidue p b s % p),hurwitzTau a)*hurwitzTau b := by
  have into (z : ℕ×ℕ) (hz : z∈S) : z.2∈hurwitzTauBin V := hurwitz_tau_mem_bin (ok z hz).2.2.1 (ok z hz).2.2.2.1
  rw [←sum_fiberwise_of_maps_to (t:=hurwitzTauBin V) into (fun z => hurwitzTau z.1*hurwitzTau z.2)]
  apply sum_le_sum;intro b _
  rw [sum_mul]
  apply weight_injection _ _ Prod.fst (fun a => hurwitzTau a*hurwitzTau b) _ _ _ |>.trans'
  · apply sum_le_sum;intro z hz;rw [(mem_filter.mp hz).2]
  · intro z hz
    obtain ⟨h,bz⟩ := mem_filter.mp hz
    obtain ⟨u,v,_,_,_,c⟩ := ok z h
    have sym : (z.1:ZMod p)=(if s then -(b:ZMod p) else (b:ZMod p)) := by
      rw [bz] at c;cases s <;> simp_all
    have nn := congrArg ZMod.val sym
    rw [ZMod.val_natCast] at nn
    refine mem_filter.mpr ⟨hurwitz_tau_mem_bin u v,nn.trans ?_⟩
    exact (Nat.mod_eq_of_lt (ZMod.val_lt _)).symm
  · intro x hx y hy eq;exact Prod.ext eq ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  · intro n _;positivity

noncomputable def hurwitzTauShift (p : ℕ) (s : Bool) (z : ℕ×ℕ) : ℤ :=
  ((z.2:ℤ)-(if s then -(z.1:ℤ) else (z.1:ℤ)))/(p:ℤ)

private theorem shift_facts {p : ℕ} [Fact p.Prime] {s : Bool} {U V : ℝ} (uv : V≤U) {z : ℕ×ℕ}
    (h : HurwitzTauBoxEntry p s U V z) :
    let j := hurwitzTauShift p s z
    ((z.2:ℤ)-j*p).natAbs=z.1 ∧ j≠0 ∧ (j.natAbs:ℝ)*(p:ℝ)≤4*U := by
  intro j
  let a : ℤ := if s then -(z.1:ℤ) else z.1
  obtain ⟨_,au,_,bv,ne,c⟩ := h
  have div : (p:ℤ)∣(z.2:ℤ)-a := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    dsimp only [a]
    cases s <;> push_cast <;> simpa using sub_eq_zero.mpr c
  have id : j*(p:ℤ)=(z.2:ℤ)-a := Int.ediv_mul_cancel div
  have sign : a.natAbs=z.1 := by cases s <;> simp [a]
  have first : ((z.2:ℤ)-j*p).natAbs=z.1 := by rw [id,sub_sub_cancel,sign]
  have nz : j≠0 := by intro e;rw [e,zero_mul,sub_zero,Int.natAbs_natCast] at first;exact ne first.symm
  have cap := Int.natAbs_sub_le (z.2:ℤ) a
  rw [←id,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,sign] at cap
  refine ⟨first,nz,?_⟩
  exact (by exact_mod_cast cap : (j.natAbs:ℝ)*p≤(z.2:ℝ)+z.1).trans (by linarith)

noncomputable def hurwitzTauShiftRange (p : ℕ) (U : ℝ) : Finset ℤ :=
  (Icc (-(⌊4*U/p⌋₊:ℤ)) (⌊4*U/p⌋₊:ℤ)).erase 0

private theorem range_card (p : ℕ) (U : ℝ) (up : 0≤U) :
    ((hurwitzTauShiftRange p U).card:ℝ)≤8*U/p := by
  let n := ⌊4*U/p⌋₊
  have z : (0:ℤ)∈Icc (-(n:ℤ)) (n:ℤ) := mem_Icc.mpr ⟨by omega,by omega⟩
  have cnt : (Icc (-(n:ℤ)) (n:ℤ)).card=2*n+1 := by rw [Int.card_Icc];omega
  have exact_ : (hurwitzTauShiftRange p U).card=2*n := by rw [hurwitzTauShiftRange,card_erase_of_mem z,cnt];omega
  rw [exact_,Nat.cast_mul,Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0≤4*U/(p:ℝ))) (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)

theorem hurwitz_tau_short_reindex (p : ℕ) [Fact p.Prime] (s : Bool) (U V : ℝ) (uv : V≤U)
    (S : Finset (ℕ×ℕ)) (ok : ∀ z∈S,HurwitzTauBoxEntry p s U V z) :
    (∑ z∈S,hurwitzTau z.1*hurwitzTau z.2)≤∑ j∈hurwitzTauShiftRange p U,
      ∑ b∈(hurwitzTauBin V).filter (fun b : ℕ => (b:ℤ)≠j*p),hurwitzTau ((b:ℤ)-j*p).natAbs*hurwitzTau b := by
  have pp := Nat.cast_pos (α:=ℝ).mpr (Fact.out : p.Prime).pos
  let g := hurwitzTauShift p s
  have into (z : ℕ×ℕ) (hz : z∈S) : g z∈hurwitzTauShiftRange p U := by
    obtain ⟨_,nz,cap⟩ := shift_facts uv (ok z hz)
    have h := Nat.le_floor ((le_div_iff₀ pp).mpr cap)
    change (g z).natAbs≤_ at h
    exact mem_erase.mpr ⟨nz,mem_Icc.mpr (by exact abs_le.mp ((Int.natCast_natAbs _).symm ▸ (show ((g z).natAbs:ℤ)≤(⌊4*U/p⌋₊:ℤ) by exact_mod_cast h)))⟩
  rw [←sum_fiberwise_of_maps_to (t:=hurwitzTauShiftRange p U) into (fun z => hurwitzTau z.1*hurwitzTau z.2)]
  apply sum_le_sum;intro j _
  let A := S.filter (fun z => g z=j)
  have eq (z : ℕ×ℕ) (hz : z∈A) : ((z.2:ℤ)-j*p).natAbs=z.1 := by
    have f := (shift_facts uv (ok z (mem_filter.mp hz).1)).1
    change ((z.2:ℤ)-g z*p).natAbs=z.1 at f
    rwa [(mem_filter.mp hz).2] at f
  have wt := weight_injection A ((hurwitzTauBin V).filter (fun b : ℕ => (b:ℤ)≠j*p)) Prod.snd
    (fun b : ℕ => hurwitzTau ((b:ℤ)-j*p).natAbs*hurwitzTau b) (by
      intro z hz;obtain ⟨_,_,bl,bu,_,_⟩ := ok z (mem_filter.mp hz).1
      refine mem_filter.mpr ⟨hurwitz_tau_mem_bin bl bu,?_⟩
      intro h
      have e := eq z hz
      rw [h,sub_self,Int.natAbs_zero] at e
      have pos := (ok z (mem_filter.mp hz).1).1
      have bpos := (ok z (mem_filter.mp hz).1).2.2.1
      have vpos : 0≤V := by
        by_contra! v;have := (ok z (mem_filter.mp hz).1).2.2.2.1;linarith [Nat.cast_nonneg (α:=ℝ) z.2]
      rw [←e,Nat.cast_zero] at pos;linarith) (by
      intro x hx y hy f;exact Prod.ext ((eq x hx).symm.trans (by rw [show x.2=y.2 from f];exact eq y hy)) f) (fun _ _ => by positivity)
  apply le_trans _ wt
  apply sum_le_sum;intro z hz;rw [eq z hz]

theorem hurwitz_tau_shift_range_count (p : ℕ) (U : ℝ) (h : 0≤U) :
    ((hurwitzTauShiftRange p U).card:ℝ)≤8*U/p := range_card p U h

theorem hurwitz_tau_shift_bound {p : ℕ} (U : ℝ) {j : ℤ} (hj : j∈hurwitzTauShiftRange p U) :
    ((j*(p:ℤ)).natAbs:ℝ)≤4*U := by
  have t := (mem_Icc.mp (mem_erase.mp hj).2)
  have a := abs_le.mpr t
  rw [←Int.natCast_natAbs] at a
  have n : j.natAbs≤⌊4*U/p⌋₊ := by exact_mod_cast a
  rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul]
  by_cases pp : p=0
  · subst p;simp [hurwitzTauShiftRange] at hj
  · have pos := Nat.cast_pos (α:=ℝ).mpr (Nat.pos_of_ne_zero pp)
    have up : 0≤4*U := by
      by_contra! h
      have zero : ⌊4*U/(p:ℝ)⌋₊=0 := Nat.floor_eq_zero.mpr (by apply lt_trans (div_neg_of_neg_of_pos h pos);norm_num)
      rw [zero] at n
      have jz := Int.natAbs_eq_zero.mp (by omega : j.natAbs=0)
      exact (mem_erase.mp hj).1 jz
    exact (le_div_iff₀ pos).mp ((by exact_mod_cast n : (j.natAbs:ℝ)≤⌊4*U/(p:ℝ)⌋₊).trans (Nat.floor_le (div_nonneg up pos.le)))

end YoungWu
end

-- TauShiuRows
section
open Finset Real
open scoped Classical
namespace YoungWu

private theorem log_power_box {p : ℕ} (pp : 1≤p) {X : ℝ} (x1 : 1≤X) (xb : X≤16*(p:ℝ)^4) (k : ℕ) :
    (log X)^k≤16^k*(1+log (p:ℝ))^k := by
  rw [←mul_pow]
  exact pow_le_pow_left₀ (log_nonneg x1) (hurwitz_tau_log_major pp (zero_lt_one.trans_le x1) xb) k

private theorem tau_bin_moment (r : ℕ) :
    ∃ D : ℝ,0≤D ∧ ∀ (p : ℕ) [Fact p.Prime] {V : ℝ},1/2≤V → V≤(p:ℝ)^4 →
    (∑ b∈hurwitzTauBin V,hurwitzTau b^r)≤D*V*(1+log (p:ℝ))^(2^r:ℕ) := by
  obtain ⟨C,cp,h⟩ := FouvryRadziwill.sum_tau_pow_le r
  refine ⟨2*C*16^(2^r:ℕ),by positivity,?_⟩
  intro p _ V vl vu
  have pp := (Fact.out : p.Prime).one_le
  have sub : hurwitzTauBin V⊆Icc 1 ⌊2*V⌋₊ := fun b hb => mem_Icc.mpr ⟨by have := (mem_Ioc.mp hb).1;omega,(mem_Ioc.mp hb).2⟩
  have z := h (2*V) (by linarith)
  change (∑ n∈Icc 1 ⌊2*V⌋₊,hurwitzTau n^r)≤_ at z
  apply (sum_le_sum_of_subset_of_nonneg sub (fun b _ _ => by positivity)).trans (z.trans ?_)
  have L := log_power_box pp (X:=2*(2*V)) (by linarith) (by nlinarith only [vu,vl]) (2^r:ℕ)
  exact (mul_le_mul_of_nonneg_left L (by nlinarith : 0≤C*(2*V))).trans_eq (by ring)

theorem hurwitz_tau_long_shiu :
    ∃ C : ℝ,∃ k : ℕ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime] (s : Bool) (U V : ℝ),
    1/2≤V → V≤U → U≤(p:ℝ)^4 → 2≤U → (2*U)^((1:ℝ)/4)≤U/p →
    ∀ S : Finset (ℕ×ℕ),(∀z∈S,HurwitzTauBoxEntry p s U V z) →
    (∑ z∈S,hurwitzTau z.1*hurwitzTau z.2)≤C*(U*V/p)*(1+log (p:ℝ))^k := by
  obtain ⟨A,k,B,ap,H⟩ := FouvryRadziwillComp.sum_tau_pow_ap_simple 1 (by decide)
  obtain ⟨D,dz,d⟩ := tau_bin_moment 1
  let K := A*(2:ℝ)^B*16^k
  have kz : 0≤K := by dsimp [K];positivity
  refine ⟨K*D,k+2,by positivity,?_⟩
  intro p _ s U V vl uv cap ul size S ok
  let W := 1+log (p:ℝ)
  have pp := (Fact.out : p.Prime).one_le
  have pr : (1:ℝ)≤p := by exact_mod_cast pp
  have wz : 0≤W := by dsimp [W];linarith [log_nonneg pr]
  have div : p.divisors.card=2 := by
    have set : p.divisors={1,p} := by
      ext x;simp only [Nat.mem_divisors,mem_insert,mem_singleton];exact ⟨fun h => (Nat.dvd_prime (Fact.out : p.Prime)).mp h.1,
        fun h => ⟨(Nat.dvd_prime (Fact.out : p.Prime)).mpr h,(Fact.out : p.Prime).ne_zero⟩⟩
    rw [set];simp [(Fact.out : p.Prime).ne_one.symm]
  have L := log_power_box pp (X:=2*U) (by linarith) (by nlinarith only [cap,ul]) k
  have row (b : ℕ) :
      (∑ a∈(hurwitzTauBin U).filter (fun a => a % p=hurwitzTauResidue p b s % p),hurwitzTau a)≤K*(U/p)*W^k := by
    have e := H U p (hurwitzTauResidue p b s) ul pp size
    simp only [pow_one,div,Nat.cast_ofNat] at e
    apply e.trans
    exact (mul_le_mul_of_nonneg_left L (by positivity : 0≤A*(U/p)*(2:ℝ)^B)).trans_eq (by dsimp [K,W];ring)
  apply (hurwitz_tau_long_reindex p s U V S ok).trans
  calc
    _ ≤ ∑ b∈hurwitzTauBin V,(K*(U/p)*W^k)*hurwitzTau b := sum_le_sum (fun b _ => mul_le_mul_of_nonneg_right (row b) (Nat.cast_nonneg _))
    _ ≤ (K*(U/p)*W^k)*(D*V*W^2) := by
      rw [←mul_sum]
      have h := d p vl (uv.trans cap)
      simp only [pow_one] at h
      exact mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by dsimp only [W];rw [pow_add];ring

theorem hurwitz_tau_short_shiu :
    ∃ C : ℝ,∃ k : ℕ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime] (s : Bool) (U V : ℝ),
    2≤V → V≤U → U≤(p:ℝ)^4 →
    (∀ b : ℝ,0≤b → b≤4*U → (10*V+b+2)^((1:ℝ)/16)≤V) →
    ∀ S : Finset (ℕ×ℕ),(∀z∈S,HurwitzTauBoxEntry p s U V z) →
    (∑ z∈S,hurwitzTau z.1*hurwitzTau z.2)≤C*(U*V/p)*(1+log (p:ℝ))^k := by
  obtain ⟨A,k,B,ap,H⟩ := FouvryRadziwillComp.sum_tau_pow_ap_shifted 2 16 (by decide) (by decide)
  obtain ⟨D,dz,d⟩ := tau_bin_moment 2
  let K := A*16^k+D
  have kz : 0≤K := by dsimp [K];positivity
  refine ⟨8*K,max k 4,by positivity,?_⟩
  intro p _ s U V vl uv cap size S ok
  let W := 1+log (p:ℝ)
  have pp := (Fact.out : p.Prime).one_le
  have pr : (1:ℝ)≤p := by exact_mod_cast pp
  have w1 : 1≤W := by dsimp [W];linarith [log_nonneg pr]
  have vp : 0≤V := by linarith
  have up := vp.trans uv
  have row (j : ℤ) (hj : j∈hurwitzTauShiftRange p U) :
      (∑ b∈(hurwitzTauBin V).filter (fun b : ℕ => (b:ℤ)≠j*p),hurwitzTau ((b:ℤ)-j*p).natAbs*hurwitzTau b)≤K*V*W^(max k 4) := by
    let F := (hurwitzTauBin V).filter (fun b : ℕ => (b:ℤ)≠j*p)
    let a := j*(p:ℤ)
    let X := 10*V+(a.natAbs:ℝ)+2
    have ab : (a.natAbs:ℝ)≤4*U := hurwitz_tau_shift_bound U hj
    have x1 : 1≤X := by dsimp [X];linarith [Nat.cast_nonneg (α:=ℝ) a.natAbs]
    have xc : X≤16*(p:ℝ)^4 := by dsimp [X];linarith
    have L := log_power_box pp x1 xc k
    let T := (Ioc ⌊V/2⌋₊ ⌊5*V/2⌋₊).filter (fun n : ℕ => (n:ℤ)≠a)
    have inc : F⊆T := by
      intro n hn
      obtain ⟨b,ne⟩ := mem_filter.mp hn
      obtain ⟨u,v⟩ := mem_Ioc.mp b
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_mono (by linarith : V/2≤V)).trans_lt u,
        v.trans (Nat.floor_mono (by linarith : 2*V≤5*V/2))⟩,ne⟩
    have h := H V 1 0 1 a vl le_rfl le_rfl (Nat.coprime_one_left _) (by simpa using size a.natAbs (Nat.cast_nonneg _) ab)
    simp only [Nat.cast_one,mul_one,div_one,Nat.mod_one,
      true_and,Nat.divisors_one,card_singleton,one_pow,eq_self] at h
    have h1 : (∑ b∈F,hurwitzTau ((b:ℤ)-a).natAbs^2)≤(A*16^k)*V*W^(max k 4) := by
      apply (sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => sq_nonneg _)).trans (h.trans ?_)
      apply (mul_le_mul_of_nonneg_left L (mul_nonneg ap.le vp)).trans
      exact (show A*V*(16^k*W^k)=(A*16^k)*V*W^k by ring).le.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w1 (le_max_left ..)) (by positivity))
    have h2 : (∑ b∈F,hurwitzTau b^2)≤D*V*W^(max k 4) := by
      apply (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _)).trans
      apply (d p (by linarith) (uv.trans cap)).trans
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w1 (le_max_right ..)) (mul_nonneg dz vp)
    have each (n : ℕ) : hurwitzTau ((n:ℤ)-a).natAbs*hurwitzTau n ≤ hurwitzTau ((n:ℤ)-a).natAbs^2+hurwitzTau n^2 := by
      let x := hurwitzTau ((n:ℤ)-a).natAbs
      let y := hurwitzTau n
      change x*y ≤ x^2+y^2
      nlinarith only [sq_nonneg (x-y),sq_nonneg x,sq_nonneg y]
    apply (sum_le_sum (s:=F) (fun n _ => each n)).trans
    rw [sum_add_distrib]
    exact (add_le_add h1 h2).trans_eq (by dsimp [K];ring)
  apply (hurwitz_tau_short_reindex p s U V uv S ok).trans ((sum_le_sum row).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (hurwitz_tau_shift_range_count p U up) (by positivity : 0≤K*V*W^(max k 4))).trans_eq (by dsimp [W];ring)

end YoungWu
end

-- ShiftedTauBox
section
open Finset Real
open scoped Classical
namespace YoungWu

private theorem bounded_modulus_box {Q p : ℕ} [Fact p.Prime] (pQ : p≤Q) (s : Bool) (U V : ℝ)
    (vl : 1/2≤V) (uv : V≤U) (uc : U≤(p:ℝ)^4) (S : Finset (ℕ×ℕ)) (ok : ∀ z∈S,HurwitzTauBoxEntry p s U V z) :
    (∑ z∈S,hurwitzTau z.1*hurwitzTau z.2)≤(4*Q*(2*(Q:ℝ)^4)^4)*(U*V/p) := by
  let M := 2*Q^4
  have cap : 2*U≤(M:ℝ) := by
    dsimp only [M];push_cast;gcongr
    exact uc.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast pQ) 4)
  have sub : S⊆(Icc 1 M)×ˢ(Icc 1 M) := by
    intro z hz
    obtain ⟨a,b,c,d,_,_⟩ := ok z hz
    apply mem_product.mpr
    exact ⟨mem_Icc.mpr ⟨by exact_mod_cast (by linarith : (0:ℝ)<z.1),by exact_mod_cast b.trans cap⟩,
      mem_Icc.mpr ⟨by exact_mod_cast (by linarith : (0:ℝ)<z.2),by exact_mod_cast d.trans ((by linarith : 2*V≤2*U).trans cap)⟩⟩
  have card := card_le_card sub
  simp only [card_product,Nat.card_Icc,Nat.add_one_sub_one] at card
  have w (z : ℕ×ℕ) (hz : z∈S) : hurwitzTau z.1*hurwitzTau z.2≤(M:ℝ)^2 := by
    obtain ⟨a,b⟩ := mem_product.mp (sub hz)
    have i := (Nat.card_divisors_le_self _).trans (mem_Icc.mp a).2
    have j := (Nat.card_divisors_le_self _).trans (mem_Icc.mp b).2
    exact_mod_cast (Nat.mul_le_mul i j).trans_eq (pow_two M).symm
  apply (sum_le_sum w).trans
  rw [sum_const,nsmul_eq_mul]
  have cnt : (S.card:ℝ)≤(M:ℝ)^2 := by exact_mod_cast card.trans_eq (pow_two M).symm
  apply (mul_le_mul_of_nonneg_right cnt (sq_nonneg _)).trans
  have u : (1/2:ℝ)≤U := vl.trans uv
  have z : 1≤4*(U*V) := by nlinarith only [mul_le_mul u vl (by norm_num : (0:ℝ)≤1/2) (by linarith : 0≤U)]
  have pp := Nat.cast_pos (α:=ℝ).mpr (Fact.out : p.Prime).pos
  have qz : 0≤(Q:ℝ) := Nat.cast_nonneg _
  have t : (p:ℝ)≤4*Q*(U*V) := (by exact_mod_cast pQ : (p:ℝ)≤Q).trans
    ((le_mul_of_one_le_right qz z).trans_eq (by ring))
  have r : 1≤4*Q*(U*V/p) := by rw [←mul_div_assoc,le_div_iff₀ pp,one_mul];exact t
  have main := le_mul_of_one_le_right (show 0≤(M:ℝ)^4 by positivity) r
  dsimp only [M] at main ⊢;push_cast at main ⊢;nlinarith only [main]

theorem hurwitz_shifted_tau_box :
    ∃ C : ℝ,∃ K : ℕ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime] (s : Bool) (U V : ℝ),
      1/2≤V → V≤U → U≤(p:ℝ)^4 → (p:ℝ)^(13/7:ℝ)≤4*U*V →
      ∀ (S : Finset (ℕ×ℕ)),(∀z∈S,HurwitzTauBoxEntry p s U V z) →
      (∑ z∈S,hurwitzTau z.1*hurwitzTau z.2)≤C*(U*V/p)*(1+Real.log (p:ℝ))^K := by
  obtain ⟨A,k,az,long⟩ := hurwitz_tau_long_shiu
  obtain ⟨B,l,bz,short⟩ := hurwitz_tau_short_shiu
  let Q : ℕ := 2^32
  let D := 4*(Q:ℝ)*(2*(Q:ℝ)^4)^4
  have dz : 0≤D := by dsimp [D];positivity
  let C := A+B+D
  have cz : 0≤C := by dsimp [C];positivity
  refine ⟨C,max k l,cz,?_⟩
  intro p _ s U V vl uv uc prod S ok
  let W := 1+Real.log (p:ℝ)
  let H := U*V/p
  have pp := (Fact.out : p.Prime).one_le
  have wz : 1≤W := by dsimp [W];linarith [Real.log_nonneg (by exact_mod_cast pp : (1:ℝ)≤p)]
  have hz : 0≤H := div_nonneg (mul_nonneg (by linarith) (by linarith)) (Nat.cast_nonneg _)
  change _≤C*H*W^(max k l)
  by_cases big : Q≤p
  · rcases hurwitz_tau_geometric_cases big vl uv prod with left|right
    · apply (long p s U V vl uv uc left.1 left.2 S ok).trans
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by dsimp [C];linarith : A≤C) hz)
        (pow_le_pow_right₀ wz (le_max_left ..)) (pow_nonneg (zero_le_one.trans wz) _) (mul_nonneg cz hz)
    · apply (short p s U V right.1 uv uc right.2 S ok).trans
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by dsimp [C];linarith : B≤C) hz)
        (pow_le_pow_right₀ wz (le_max_right ..)) (pow_nonneg (zero_le_one.trans wz) _) (mul_nonneg cz hz)
  · apply (bounded_modulus_box (le_of_not_ge big) s U V vl uv uc S ok).trans
    exact (mul_le_mul_of_nonneg_right (by dsimp [C];linarith : D≤C) hz).trans
      (le_mul_of_one_le_right (mul_nonneg cz hz) (one_le_pow₀ wz))

end YoungWu
end

-- LatticeStrip
section
open Finset
open scoped Classical
namespace YoungWu

noncomputable def hurwitzLatticeBox (p v w x y H J : ℤ) : Finset (ℤ×ℤ) :=
  ((Ioc x (x+H)) ×ˢ (Ioc y (y+J))).filter (fun z => p ∣ w*z.1+v*z.2)

private noncomputable def layers (p l u : ℤ) := Ioc ⌊(l:ℝ)/p⌋ ⌊(u:ℝ)/p⌋

private theorem mem_layers {p l u m : ℤ} (pp : 0<p) :
    m∈layers p l u ↔ l<p*m ∧ p*m≤u := by
  have pr : (0:ℝ)<p := by exact_mod_cast pp
  rw [layers,mem_Ioc,Int.floor_lt,Int.le_floor,div_lt_iff₀ pr,le_div_iff₀ pr]
  rw [mul_comm (m:ℝ),mul_comm p m]
  simp only [←Int.cast_mul,Int.cast_lt,Int.cast_le,mul_comm p m]

private theorem layers_upper {p l u : ℤ} (pp : 0<p) (lu : l≤u) :
    ((layers p l u).card:ℝ)≤((u:ℝ)-l)/p+1 := by
  have pr : 0≤(p:ℝ) := by exact_mod_cast pp.le
  have f := Int.floor_mono (div_le_div_of_nonneg_right (by exact_mod_cast lu : (l:ℝ)≤u) pr)
  have e : ((layers p l u).card:ℤ)=⌊(u:ℝ)/p⌋-⌊(l:ℝ)/p⌋ := Int.card_Ioc_of_le _ _ f
  have r := congrArg (fun n : ℤ => (n:ℝ)) e
  push_cast at r
  rw [sub_div];linarith only [r,Int.floor_le ((u:ℝ)/p),Int.lt_floor_add_one ((l:ℝ)/p)]

private theorem layers_lower {p l u : ℤ} :
    ((u:ℝ)-l)/p-1≤((layers p l u).card:ℝ) := by
  have e : ⌊(u:ℝ)/p⌋-⌊(l:ℝ)/p⌋≤((layers p l u).card:ℤ) := by
    rw [layers,Int.card_Ioc];exact Int.self_le_toNat _
  have r : (⌊(u:ℝ)/p⌋:ℝ)-(⌊(l:ℝ)/p⌋:ℝ)≤((layers p l u).card:ℝ) := by exact_mod_cast e
  rw [sub_div];linarith only [r,Int.floor_le ((l:ℝ)/p),Int.lt_floor_add_one ((u:ℝ)/p)]

private theorem layer_solution {v w : ℤ} (vp : 0<v) (co : IsCoprime v w) (x n : ℤ) :
    ∃ h j : ℤ,x<h ∧ h≤x+v ∧ w*h+v*j=n := by
  obtain ⟨a,b,ab⟩ := co
  obtain ⟨t,mem,_⟩ := existsUnique_add_zsmul_mem_Ioc vp (b*n) x
  rw [zsmul_eq_mul] at mem
  exact ⟨b*n+t*v,a*n-t*w,mem.1,mem.2,by linear_combination n*ab⟩

private theorem strip_upper {p v w : ℤ} (pp : 0<p) (vp : 0<v) (wp : 0<w) (co : IsCoprime v w)
    (x y H J : ℤ) (hz : 0≤H) (jz : 0≤J) (hv : H≤v) :
    ((hurwitzLatticeBox p v w x y H J).card:ℝ)≤((w:ℝ)*H+v*J)/p+1 := by
  let D (z : ℤ×ℤ) := w*z.1+v*z.2
  let f (z : ℤ×ℤ) := D z / p
  let l := w*x+v*y
  let u := w*(x+H)+v*(y+J)
  have facts (z : ℤ×ℤ) (zz : z∈hurwitzLatticeBox p v w x y H J) :
      p*f z=D z ∧ x<z.1 ∧ z.1≤x+H ∧ y<z.2 ∧ z.2≤y+J := by
    obtain ⟨i,d⟩ := mem_filter.mp zz
    obtain ⟨a,b⟩ := mem_product.mp i
    exact ⟨Int.mul_ediv_cancel' d,(mem_Ioc.mp a).1,(mem_Ioc.mp a).2,mem_Ioc.mp b⟩
  have cnt : (hurwitzLatticeBox p v w x y H J).card≤(layers p l u).card := by
    apply card_le_card_of_injOn f
    · intro z zz
      obtain ⟨e,a,b,c,d⟩ := facts z zz
      rw [mem_coe,mem_layers pp,e]
      exact ⟨add_lt_add (mul_lt_mul_of_pos_left a wp) (mul_lt_mul_of_pos_left c vp), add_le_add (mul_le_mul_of_nonneg_left b wp.le) (mul_le_mul_of_nonneg_left d vp.le)⟩
    · intro z zz t tt same
      obtain ⟨ze,za,zb,_,_⟩ := facts z zz
      obtain ⟨te,ta,tb,_,_⟩ := facts t tt
      have eq := ze.symm.trans ((congrArg (p*·) same).trans te)
      change w*z.1+v*z.2=w*t.1+v*t.2 at eq
      have div : v ∣ w*(z.1-t.1) := ⟨t.2-z.2,by linear_combination eq⟩
      have h := Int.eq_zero_of_abs_lt_dvd (co.dvd_of_dvd_mul_left div) (abs_lt.mpr (by constructor <;> omega))
      have fst : z.1=t.1 := sub_eq_zero.mp h
      rw [fst,add_right_inj] at eq
      exact Prod.ext fst (mul_left_cancel₀ vp.ne' eq)
  have lu : l≤u := add_le_add (mul_le_mul_of_nonneg_left (by omega : x≤x+H) wp.le) (mul_le_mul_of_nonneg_left (by omega : y≤y+J) vp.le)
  apply (by exact_mod_cast cnt : ((hurwitzLatticeBox p v w x y H J).card:ℝ)≤((layers p l u).card:ℝ)).trans ((layers_upper pp lu).trans_eq ?_)
  dsimp [l,u];push_cast;ring

private theorem strip_lower {p v w : ℤ} (pp : 0<p) (vp : 0<v) (wp : 0<w) (co : IsCoprime v w)
    (x y J : ℤ) :
    ((v:ℝ)*J-w*v)/p-1≤((hurwitzLatticeBox p v w x y v J).card:ℝ) := by
  let l := w*(x+v)+v*y
  let u := w*x+v*(y+J)
  let f (z : ℤ×ℤ) := (w*z.1+v*z.2)/p
  have cnt : (layers p l u).card≤(hurwitzLatticeBox p v w x y v J).card := by
    apply card_le_card_of_surjOn f
    intro m hm
    obtain ⟨a,b⟩ := (mem_layers pp).mp hm
    obtain ⟨h,j,hx,xh,e⟩ := layer_solution vp co x (p*m)
    have j1 : y<j := by
      apply lt_of_mul_lt_mul_left (a:=v) _ vp.le
      have z := mul_le_mul_of_nonneg_left xh wp.le
      dsimp [l] at a;linarith only [a,z,e]
    have j2 : j≤y+J := by
      apply le_of_mul_le_mul_left (a:=v) _ vp
      have z := mul_le_mul_of_nonneg_left hx.le wp.le
      dsimp [u] at b;linarith only [b,z,e]
    exact ⟨(h,j),mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨hx,xh⟩,mem_Ioc.mpr ⟨j1,j2⟩⟩,⟨m,e⟩⟩,
      by dsimp [f];rw [e,Int.mul_ediv_cancel_left _ pp.ne']⟩
  apply le_trans _ ((layers_lower (p:=p) (l:=l) (u:=u)).trans (by exact_mod_cast cnt))
  dsimp [l,u];push_cast;apply le_of_eq;ring

theorem hurwitz_lattice_complete_strip {p v w : ℤ} (pp : 0<p) (vp : 0<v) (wp : 0<w) (co : IsCoprime v w)
    (x y J : ℤ) (jz : 0≤J) :
    |((hurwitzLatticeBox p v w x y v J).card:ℝ)-(v:ℝ)*J/p|≤1+(w:ℝ)*v/p := by
  have u := strip_upper pp vp wp co x y v J vp.le jz le_rfl
  have l := strip_lower pp vp wp co x y J
  rw [add_div] at u
  rw [sub_div] at l
  exact abs_le.mpr (by constructor <;> linarith)

theorem hurwitz_lattice_partial_strip {p v w : ℤ} (pp : 0<p) (vp : 0<v) (wp : 0<w) (co : IsCoprime v w)
    (x y H J : ℤ) (hz : 0≤H) (jz : 0≤J) (hv : H≤v) :
    |((hurwitzLatticeBox p v w x y H J).card:ℝ)-(H:ℝ)*J/p|≤1+((w:ℝ)*H+v*J)/p := by
  have u := strip_upper pp vp wp co x y H J hz jz hv
  have prod := div_nonneg (mul_nonneg (by exact_mod_cast hz : 0≤(H:ℝ)) (by exact_mod_cast jz : 0≤(J:ℝ))) (by exact_mod_cast pp.le : 0≤(p:ℝ))
  have bigger := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hv : (H:ℝ)≤v) (by exact_mod_cast jz : 0≤(J:ℝ))) (by exact_mod_cast pp.le : 0≤(p:ℝ))
  have w0 := div_nonneg (mul_nonneg (by exact_mod_cast wp.le : 0≤(w:ℝ)) (by exact_mod_cast hz : 0≤(H:ℝ))) (by exact_mod_cast pp.le : 0≤(p:ℝ))
  rw [add_div] at u ⊢
  exact abs_le.mpr (by constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (hurwitzLatticeBox p v w x y H J).card])

end YoungWu
end

-- LatticeRectangle
section
open Finset
open scoped Classical
namespace YoungWu

private theorem count_split (p v w x y A B J : ℤ) (a0 : 0≤A) (b0 : 0≤B) :
    (hurwitzLatticeBox p v w x y (A+B) J).card=(hurwitzLatticeBox p v w x y A J).card+
      (hurwitzLatticeBox p v w (x+A) y B J).card := by
  have eq : hurwitzLatticeBox p v w x y (A+B) J=hurwitzLatticeBox p v w x y A J ∪
      hurwitzLatticeBox p v w (x+A) y B J := by
    ext z
    simp only [hurwitzLatticeBox,mem_filter,mem_product,mem_Ioc,mem_union]
    by_cases d : p ∣ w*z.1+v*z.2
    · simp only [d,and_true];omega
    · simp [d]
  rw [eq,card_union_of_disjoint]
  apply disjoint_left.mpr
  intro z h k
  have a := (mem_Ioc.mp (mem_product.mp (mem_filter.mp h).1).1).2
  have b := (mem_Ioc.mp (mem_product.mp (mem_filter.mp k).1).1).1
  omega

private theorem strip_sum {p v w : ℤ} (pp : 0<p) (vp : 0<v) (wp : 0<w) (co : IsCoprime v w)
    (x y J R : ℤ) (jz : 0≤J) (rz : 0≤R) (rv : R≤v) (n : ℕ) :
    let H := R+(n:ℤ)*v
    |((hurwitzLatticeBox p v w x y H J).card:ℝ)-(H:ℝ)*J/p|≤
      n*(1+(w:ℝ)*v/p)+(1+((w:ℝ)*R+v*J)/p) := by
  induction n with
  | zero => simpa using hurwitz_lattice_partial_strip pp vp wp co x y R J rz jz rv
  | succ n ih =>
    let A := R+(n:ℤ)*v
    have az : 0≤A := add_nonneg rz (mul_nonneg (Int.natCast_nonneg _) vp.le)
    intro H
    have he : H=A+v := by dsimp [H,A];ring
    rw [he,count_split _ _ _ _ _ _ _ _ az vp.le,Nat.cast_add,Int.cast_add,Nat.cast_succ]
    let Z := ((hurwitzLatticeBox p v w x y A J).card:ℝ)-(A:ℝ)*J/p
    let Y := ((hurwitzLatticeBox p v w (x+A) y v J).card:ℝ)-(v:ℝ)*J/p
    rw [show ((hurwitzLatticeBox p v w x y A J).card:ℝ)+((hurwitzLatticeBox p v w (x+A) y v J).card:ℝ)-((A:ℝ)+v)*J/p=Z+Y by
      dsimp [Z,Y];ring]
    apply (abs_add_le Z Y).trans
    exact (add_le_add ih (hurwitz_lattice_complete_strip pp vp wp co (x+A) y J jz)).trans_eq (by ring)

private theorem first_direction {p v w : ℤ} (pp : 0<p) (vp : 0<v) (wp : 0<w) (co : IsCoprime v w)
    (x y H J : ℤ) (hz : 0≤H) (jz : 0≤J) :
    |((hurwitzLatticeBox p v w x y H J).card:ℝ)-(H:ℝ)*J/p|≤
      1+((w:ℝ)*H+v*J)/p+(H:ℝ)/v := by
  let n := (H/v).toNat
  let R := H % v
  have e : R+(n:ℤ)*v=H := by
    dsimp [R,n];rw [Int.toNat_of_nonneg (Int.ediv_nonneg hz vp.le),mul_comm];exact Int.emod_add_mul_ediv ..
  have rz : 0≤R := Int.emod_nonneg _ vp.ne'
  have rv : R≤v := (Int.emod_lt_of_pos H vp).le
  have z := strip_sum pp vp wp co x y J R jz rz rv n
  dsimp only at z
  rw [e] at z
  have E : (R:ℝ)+(n:ℝ)*v=H := by exact_mod_cast e
  have N : (n:ℝ)≤(H:ℝ)/v := (le_div_iff₀ (by exact_mod_cast vp : (0:ℝ)<v)).mpr (by linarith [show (0:ℝ)≤R by exact_mod_cast rz])
  apply z.trans
  calc
    _ = 1+((w:ℝ)*H+v*J)/p+n := by rw [←E];ring
    _ ≤ _ := add_le_add le_rfl N

private theorem count_swapped (p v w x y H J : ℤ) :
    (hurwitzLatticeBox p v w x y H J).card=(hurwitzLatticeBox p w v y x J H).card := by
  have one (p v w x y H J : ℤ) : (hurwitzLatticeBox p v w x y H J).card≤(hurwitzLatticeBox p w v y x J H).card := by
    apply card_le_card_of_injOn Prod.swap _ Prod.swap_injective.injOn
    intro z hz
    obtain ⟨a,d⟩ := mem_filter.mp hz
    obtain ⟨b,c⟩ := mem_product.mp a
    exact mem_filter.mpr ⟨mem_product.mpr ⟨c,b⟩,by change p∣v*z.2+w*z.1;rw [add_comm];exact d⟩
  exact le_antisymm (one ..) (one ..)

theorem hurwitz_lattice_rectangle {p v w : ℤ} (pp : 0<p) (vp : 0<v) (wp : 0<w) (co : IsCoprime v w)
    (x y H J : ℤ) (hz : 0≤H) (jz : 0≤J) :
    |((hurwitzLatticeBox p v w x y H J).card:ℝ)-(H:ℝ)*J/p|≤
      1+((w:ℝ)*H+v*J)/p+min ((H:ℝ)/v) ((J:ℝ)/w) := by
  rw [add_min]
  apply le_min (first_direction pp vp wp co x y H J hz jz)
  have z := first_direction pp wp vp co.symm y x J H jz hz
  rwa [count_swapped,mul_comm (J:ℝ),add_comm ((v:ℝ)*J)] at z

end YoungWu
end

-- LatticeGcd
section
open Finset
open scoped Classical
namespace YoungWu

noncomputable def hurwitzCongruenceRectangle (p a b : ℕ) (mirror : Bool) (x y H J : ℕ) :=
  ((Ioc x (x+H)) ×ˢ (Ioc y (y+J))).filter
    (fun z : ℕ×ℕ => (b:ZMod p)*z.1=if mirror then -(a:ZMod p)*z.2 else (a:ZMod p)*z.2)

private def flip (s : Bool) (j : ℤ) := if s then j else -j
private def base (s : Bool) (y J : ℕ) : ℤ := if s then y else -(y:ℤ)-J-1

private theorem flip_twice (s : Bool) (j : ℤ) : flip s (flip s j)=j := by cases s <;> simp [flip]

private theorem flip_interval (s : Bool) (y J : ℕ) (j : ℤ) :
    flip s j∈Ioc (base s y J) (base s y J+J) ↔ (y:ℤ)<j ∧ j≤(y:ℤ)+J := by
  cases s
  · simp [flip,base,mem_Ioc];omega
  · simp [flip,base,mem_Ioc]

private theorem count_as_box (p a b : ℕ) (s : Bool) (x y H J : ℕ) :
    (hurwitzCongruenceRectangle p a b s x y H J).card=
    (hurwitzLatticeBox p a b x (base s y J) H J).card := by
  let f (z : ℕ×ℕ) : ℤ×ℤ := (z.1,flip s z.2)
  have law (h j : ℕ) : (p:ℤ)∣(b:ℤ)*h+(a:ℤ)*flip s j ↔
      (b:ZMod p)*h=if s then -(a:ZMod p)*j else (a:ZMod p)*j := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    cases s <;> simp [flip,←sub_eq_add_neg,add_eq_zero_iff_eq_neg,sub_eq_zero]
  have iff_ (z : ℕ×ℕ) : f z ∈ hurwitzLatticeBox p a b x (base s y J) H J ↔
      z∈hurwitzCongruenceRectangle p a b s x y H J := by
    simp only [hurwitzLatticeBox,hurwitzCongruenceRectangle,mem_filter,mem_product,f]
    rw [flip_interval,law]
    simp only [mem_Ioc,←Nat.cast_add,Nat.cast_lt,Nat.cast_le]
  apply card_nbij f (fun z hz => (iff_ z).mpr hz)
  · intro z _ t _ e
    have h := congrArg Prod.fst e
    have j := congrArg (fun k : ℤ×ℤ => flip s k.2) e
    dsimp only [f] at h j
    simp only [flip_twice] at j
    exact Prod.ext (by exact_mod_cast h) (by exact_mod_cast j)
  · intro z hz
    obtain ⟨u,v⟩ := mem_product.mp (mem_filter.mp hz).1
    have h1 := (mem_Ioc.mp u).1
    have j1 := (flip_interval s y J (flip s z.2)).mp (by simpa only [flip_twice] using v)
    have H0 : 0≤z.1 := by omega
    have J0 : 0≤flip s z.2 := by omega
    let k : ℕ×ℕ := (z.1.toNat,(flip s z.2).toNat)
    have e : f k=z := Prod.ext (Int.toNat_of_nonneg H0) (by dsimp [f,k];rw [Int.toNat_of_nonneg J0,flip_twice])
    exact ⟨k,(iff_ _).mp (e ▸ hz),e⟩

theorem hurwitz_rectangle_reduce_gcd (p a b : ℕ) [Fact p.Prime] (gp : ¬p∣a.gcd b)
    (s : Bool) (x y H J : ℕ) : hurwitzCongruenceRectangle p a b s x y H J=
    hurwitzCongruenceRectangle p (a/a.gcd b) (b/a.gcd b) s x y H J := by
  let g := a.gcd b
  have gz : (g:ZMod p)≠0 := fun z => gp ((ZMod.natCast_eq_zero_iff ..).mp z)
  have A : (a:ZMod p)=(g:ZMod p)*((a/g:ℕ):ZMod p) := by rw [←Nat.cast_mul,Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)]
  have B : (b:ZMod p)=(g:ZMod p)*((b/g:ℕ):ZMod p) := by rw [←Nat.cast_mul,Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)]
  ext z
  simp only [hurwitzCongruenceRectangle,mem_filter,and_congr_right_iff]
  intro _
  change (b:ZMod p)*z.1=(if s then -(a:ZMod p)*z.2 else (a:ZMod p)*z.2) ↔ _
  cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · rw [A,B,mul_assoc,mul_assoc,mul_right_inj' gz]
  · rw [A,B,mul_assoc,neg_mul,mul_assoc,←mul_neg,mul_right_inj' gz,neg_mul]

theorem hurwitz_lattice_gcd_rectangle (p a b : ℕ) [Fact p.Prime] (ap : 0<a) (bp : 0<b)
    (gp : ¬p∣a.gcd b) (mirror : Bool) (x y H J : ℕ) :
    |((hurwitzCongruenceRectangle p a b mirror x y H J).card:ℝ)-(H:ℝ)*J/p| ≤
      1+((b:ℝ)*H+a*J)/((a.gcd b:ℝ)*p)+(a.gcd b:ℝ)*min ((H:ℝ)/a) ((J:ℝ)/b) := by
  let g := a.gcd b
  have gn : 0<g := Nat.gcd_pos_of_pos_left _ ap
  have gr : (0:ℝ)<g := by exact_mod_cast gn
  have pn := (Fact.out : p.Prime).pos
  have co := (Nat.coprime_div_gcd_div_gcd gn).isCoprime
  have apr := Nat.div_gcd_pos_of_pos_left b ap
  have bpr := Nat.div_gcd_pos_of_pos_right a bp
  rw [hurwitz_rectangle_reduce_gcd p a b gp,count_as_box]
  have q := hurwitz_lattice_rectangle (p:=(p:ℤ)) (v:=((a/g:ℕ):ℤ)) (w:=((b/g:ℕ):ℤ))
    (by exact_mod_cast pn) (by exact_mod_cast apr) (by exact_mod_cast bpr) co x (base mirror y J) H J
    (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  simp only [Int.cast_natCast] at q
  apply q.trans_eq
  rw [Nat.cast_div (Nat.gcd_dvd_left a b) gr.ne',Nat.cast_div (Nat.gcd_dvd_right a b) gr.ne',
    mul_min_of_nonneg _ _ gr.le]
  congr 1
  · congr 1;ring
  · congr 1 <;> field_simp <;> ring

end YoungWu
end

-- PrimitiveLinearBox
section
open Finset Real
open scoped Classical
namespace YoungWu

noncomputable def hurwitzLinearDiscrepancy (p a b : ℕ) (s : Bool) (h j : ℕ) : ℝ :=
  (if (b:ZMod p)*h=(if s then -(a:ZMod p)*j else (a:ZMod p)*j) then 1 else 0)-1/p

private theorem grid {p a b : ℕ} [Fact p.Prime] (ap : 0<a) (bp : 0<b) (gp : ¬p∣Nat.gcd a b)
    (s : Bool) {x X y Y : ℕ} (xX : x≤X) (yY : y≤Y) :
    |∑ h∈Ioc x X,∑ j∈Ioc y Y,hurwitzLinearDiscrepancy p a b s h j|≤
      1+((b:ℝ)*(X-x:ℕ)+(a:ℝ)*(Y-y:ℕ))/((Nat.gcd a b:ℝ)*p)+
        (Nat.gcd a b:ℝ)*min (((X-x:ℕ):ℝ)/a) (((Y-y:ℕ):ℝ)/b) := by
  have H := hurwitz_lattice_gcd_rectangle p a b ap bp gp s x y (X-x) (Y-y)
  have eq : (∑ h∈Ioc x X,∑ j∈Ioc y Y,hurwitzLinearDiscrepancy p a b s h j)=
      ((hurwitzCongruenceRectangle p a b s x y (X-x) (Y-y)).card:ℝ)-((X-x:ℕ):ℝ)*(Y-y:ℕ)/p := by
    unfold hurwitzLinearDiscrepancy hurwitzCongruenceRectangle
    rw [Nat.add_sub_of_le xX,Nat.add_sub_of_le yY]
    rw [←sum_product (f:=fun z : ℕ×ℕ => (if (b:ZMod p)*z.1=(if s then -(a:ZMod p)*z.2 else (a:ZMod p)*z.2) then (1:ℝ) else 0)-1/p),sum_sub_distrib,←sum_filter,sum_const,sum_const]
    simp only [nsmul_eq_mul,mul_one,card_product,Nat.card_Ioc,Nat.cast_mul];ring
  rwa [eq]

private theorem length_bound {x X d H : ℕ} (a : x≤X) (b : X-x≤H) (dp : 0<d) (dh : d≤H) :
    ((X/d-x/d:ℕ):ℝ)≤2*(H:ℝ)/d := by
  have e1 := Nat.div_mul_le_self X d
  have e2 := Nat.div_add_mod x d
  have e3 := Nat.mod_lt x dp
  rw [Nat.mul_comm d (x/d)] at e2
  have e : (X/d-x/d)*d≤2*H := by rw [Nat.sub_mul];omega
  apply (le_div_iff₀ (Nat.cast_pos.mpr dp)).mpr
  exact_mod_cast e

private theorem scaled {p a b d e : ℕ} [Fact p.Prime] (ap : 0<a) (al : a<p) (bp : 0<b) (bl : b<p)
    (da : d∣a) (eb : e∣b) (s : Bool) (h j : ℕ) :
    hurwitzLinearDiscrepancy p a b s (d*h) (e*j)=hurwitzLinearDiscrepancy p (a/d) (b/e) s h j := by
  have un {u v : ℕ} (vp : 0<v) (vl : v<p) (d : u∣v) : (u:ZMod p)≠0 := by
    intro eq
    exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_dvd_of_pos d vp) ((Nat.le_of_dvd vp d).trans_lt vl)) ((ZMod.natCast_eq_zero_iff ..).mp eq)
  have nz := mul_ne_zero (un ap al da) (un bp bl eb)
  have A : (a:ZMod p)=((a/d:ℕ):ZMod p)*d := by rw [←Nat.cast_mul,Nat.div_mul_cancel da]
  have B : (b:ZMod p)=((b/e:ℕ):ZMod p)*e := by rw [←Nat.cast_mul,Nat.div_mul_cancel eb]
  have equiv : (b:ZMod p)*((d*h:ℕ):ZMod p)=(if s then -(a:ZMod p)*((e*j:ℕ):ZMod p) else (a:ZMod p)*((e*j:ℕ):ZMod p)) ↔
      ((b/e:ℕ):ZMod p)*h=(if s then -((a/d:ℕ):ZMod p)*j else ((a/d:ℕ):ZMod p)*j) := by
    calc
      _ ↔ ((d:ZMod p)*e)*(((b/e:ℕ):ZMod p)*h)=((d:ZMod p)*e)*(if s then -((a/d:ℕ):ZMod p)*j else ((a/d:ℕ):ZMod p)*j) := by
        rw [B,A,Nat.cast_mul,Nat.cast_mul]
        cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> ring_nf
      _ ↔ _ := mul_right_inj' nz
  unfold hurwitzLinearDiscrepancy;simp only [equiv]

private theorem reduced_error {p a b : ℕ} [Fact p.Prime] (ap : 0<a) (al : a<p) (bp : 0<b) (bl : b<p)
    (s : Bool) {x X y Y H J d e : ℕ} (aH : a≤H) (bJ : b≤J) (xX : x≤X) (yY : y≤Y)
    (hh : X-x≤H) (jj : Y-y≤J) (da : d∣a) (eb : e∣b) :
    |∑ h∈Ioc (x/d) (X/d),∑ j∈Ioc (y/e) (Y/e),hurwitzLinearDiscrepancy p a b s (d*h) (e*j)|≤
      2*(1+((b:ℝ)*H+a*J)/p+(Nat.gcd a b:ℝ)*min ((H:ℝ)/a) ((J:ℝ)/b)) := by
  let u := a/d
  let v := b/e
  let g := Nat.gcd u v
  have dp := Nat.pos_of_dvd_of_pos da ap
  have ep := Nat.pos_of_dvd_of_pos eb bp
  have ud : u*d=a := Nat.div_mul_cancel da
  have ve : v*e=b := Nat.div_mul_cancel eb
  have up : 0<u := Nat.pos_of_mul_pos_right (ud.symm ▸ ap)
  have vp : 0<v := Nat.pos_of_mul_pos_right (ve.symm ▸ bp)
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ up
  have ga : g∣a := (Nat.gcd_dvd_left ..).trans (ud ▸ dvd_mul_right u d)
  have gb : g∣b := (Nat.gcd_dvd_right ..).trans (ve ▸ dvd_mul_right v e)
  have gl : g≤Nat.gcd a b := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ ap) (Nat.dvd_gcd ga gb)
  have np : ¬p∣g := Nat.not_dvd_of_pos_of_lt gp ((Nat.le_of_dvd ap ga).trans_lt al)
  simp_rw [scaled ap al bp bl da eb s]
  have G := grid up vp np s (x:=x/d) (X:=X/d) (y:=y/e) (Y:=Y/e) (Nat.div_le_div_right xX) (Nat.div_le_div_right yY)
  apply G.trans
  let I : ℝ := (X/d-x/d:ℕ)
  let K : ℝ := (Y/e-y/e:ℕ)
  have i0 : 0≤I := Nat.cast_nonneg _
  have k0 : 0≤K := Nat.cast_nonneg _
  have il : I≤2*(H:ℝ)/d := length_bound xX hh dp ((Nat.le_of_dvd ap da).trans aH)
  have kl : K≤2*(J:ℝ)/e := length_bound yY jj ep ((Nat.le_of_dvd bp eb).trans bJ)
  have p0 := Nat.cast_pos (α:=ℝ).mpr (Fact.out : p.Prime).pos
  have g1 : (1:ℝ)≤g := by exact_mod_cast gp
  have ub : (u:ℝ)≤a := by exact_mod_cast Nat.div_le_self a d
  have vb : (v:ℝ)≤b := by exact_mod_cast Nat.div_le_self b e
  have il2 := il.trans (div_le_self (by positivity : 0≤2*(H:ℝ)) (show (1:ℝ)≤d by exact_mod_cast dp))
  have kl2 := kl.trans (div_le_self (by positivity : 0≤2*(J:ℝ)) (show (1:ℝ)≤e by exact_mod_cast ep))
  have mass : ((v:ℝ)*I+u*K)/((g:ℝ)*p)≤2*((b*H+a*J:ℕ):ℝ)/p := by
    apply (div_le_div_of_nonneg_left (by positivity) p0 (le_mul_of_one_le_left p0.le g1)).trans
    apply div_le_div_of_nonneg_right _ p0.le
    push_cast
    nlinarith only [mul_le_mul vb il2 i0 (Nat.cast_nonneg _),mul_le_mul ub kl2 k0 (Nat.cast_nonneg _)]
  have rat {I : ℝ} {a u H d : ℕ} (d0 : 0<d) (u0 : 0<u) (equ : u*d=a) (h : I≤2*(H:ℝ)/d) :
      I/u≤2*((H:ℝ)/a) := by
    apply (div_le_div_of_nonneg_right h (Nat.cast_nonneg u)).trans_eq
    rw [←equ,Nat.cast_mul];ring
  have mins := min_le_min (rat dp up ud il) (rat ep vp ve kl)
  rw [←mul_min_of_nonneg _ _ (by norm_num : (0:ℝ)≤2)] at mins
  have low := mul_le_mul (Nat.cast_le.mpr gl : (g:ℝ)≤(a.gcd b:ℝ)) mins (le_min (by positivity) (by positivity)) (Nat.cast_nonneg _)
  change 1+((v:ℝ)*I+u*K)/((g:ℝ)*p)+(g:ℝ)*min (I/u) (K/v)≤_
  push_cast at mass
  ring_nf at mass low ⊢
  linarith only [mass,low]

theorem hurwitz_same_primitive_prefix (p a b : ℕ) [Fact p.Prime] (ap : 0<a) (al : a<p) (bp : 0<b) (bl : b<p)
    (s : Bool) {x X y Y H J : ℕ} (aH : a≤H) (bJ : b≤J) (xX : x≤X) (yY : y≤Y)
    (hh : X-x≤H) (jj : Y-y≤J) :
    |∑ h∈(Ioc x X).filter (fun h=>h.Coprime a),∑ j∈(Ioc y Y).filter (fun j=>j.Coprime b),
      hurwitzLinearDiscrepancy p a b s h j|≤
    2*(a.divisors.card:ℝ)*b.divisors.card*
      (1+((b:ℝ)*H+a*J)/p+(Nat.gcd a b:ℝ)*min ((H:ℝ)/a) ((J:ℝ)/b)) := by
  rw [hurwitz_primitive_rectangle_moebius ap bp]
  let M := 2*(1+((b:ℝ)*H+a*J)/p+(Nat.gcd a b:ℝ)*min ((H:ℝ)/a) ((J:ℝ)/b))
  have row (d : ℕ) (hd : d∈a.divisors) (e : ℕ) (he : e∈b.divisors) :
      |(ArithmeticFunction.moebius d:ℝ)*(ArithmeticFunction.moebius e:ℝ)*
        (∑ h∈Ioc (x/d) (X/d),∑ j∈Ioc (y/e) (Y/e),hurwitzLinearDiscrepancy p a b s (d*h) (e*j))|≤M := by
    have md : |(ArithmeticFunction.moebius d:ℝ)|≤1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d)
    have me : |(ArithmeticFunction.moebius e:ℝ)|≤1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=e)
    rw [abs_mul,abs_mul]
    have g := reduced_error ap al bp bl s aH bJ xX yY hh jj (Nat.mem_divisors.mp hd).1 (Nat.mem_divisors.mp he).1
    exact (mul_le_of_le_one_left (abs_nonneg _) ((mul_le_mul md me (abs_nonneg _) zero_le_one).trans_eq (one_mul _))).trans g
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (fun d hd => (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun e he => row d hd e he)))).trans_eq
  simp only [sum_const,nsmul_eq_mul];dsimp [M];ring

end YoungWu
end

-- BadAspectCount
section
open Finset
namespace YoungWu

def HurwitzBadAspect (W : ℕ) (x y : ℕ×ℕ) : Prop :=
  x.2≤W ∨ y.2≤W ∨ x.1-x.2≤W ∨ y.1-y.2≤W ∨ Nat.dist (x.1-x.2) (y.1-y.2)≤W

private def code (W : ℕ) (x y : ℕ×ℕ) : ℕ×ℕ×ℕ :=
  let d := x.1-x.2
  let e := y.1-y.2
  if x.2≤W then (0,y.2,x.2) else
  if y.2≤W then (1,x.2,y.2) else
  if d≤W then (2,y.2,d) else
  if e≤W then (3,x.2,e) else
  if e≤d then (4,e,d-e) else (5,d,e-d)

private def fromShort (a k : ℕ) : ℕ×ℕ := (a-k,k)
private def fromAspect (a d : ℕ) : ℕ×ℕ := fromShort a ((a-d)/2)

private def decode (a b : ℕ) (C : ℕ×ℕ×ℕ) : (ℕ×ℕ)×(ℕ×ℕ) :=
  let n := C.2.1
  let k := C.2.2
  match C.1 with
  | 0 => (fromShort a k,fromShort b n)
  | 1 => (fromShort a n,fromShort b k)
  | 2 => (fromAspect a k,fromShort b n)
  | 3 => (fromShort a n,fromAspect b k)
  | 4 => (fromAspect a (n+k),fromAspect b n)
  | _ => (fromAspect a n,fromAspect b (n+k))

private theorem recover (W : ℕ) (x y : ℕ×ℕ) (h : x.2≤x.1) (j : y.2≤y.1) :
    decode (x.1+x.2) (y.1+y.2) (code W x y)=(x,y) := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  change b≤a at h
  change d≤c at j
  simp only [code]
  split_ifs <;> simp [decode,fromShort,fromAspect] <;> omega

private theorem code_range (N W : ℕ) (x y : ℕ×ℕ) (h : x.2≤x.1) (j : y.2≤y.1) (i : x.1≤N) (l : y.1≤N)
    (bad : HurwitzBadAspect W x y) : code W x y ∈ range 6 ×ˢ range (N+1) ×ˢ range (W+1) := by
  simp only [HurwitzBadAspect,Nat.dist] at bad
  simp only [code]
  split_ifs <;> simp only [mem_product,mem_range] <;> omega

theorem hurwitz_bad_aspect_card (N u v w W : ℕ) (S : Finset ((ℕ×ℕ)×(ℕ×ℕ)))
    (scope : ∀ z∈S,z.1.2≤z.1.1 ∧ z.2.2≤z.2.1 ∧ z.1.1≤N ∧ z.2.1≤N ∧
      z.1.1+z.1.2∈Icc u (u+w) ∧ z.2.1+z.2.2∈Icc v (v+w) ∧ HurwitzBadAspect W z.1 z.2) :
    S.card≤6*(N+1)*(w+1)^2*(W+1) := by
  let T := (Icc u (u+w) ×ˢ Icc v (v+w)) ×ˢ (range 6 ×ˢ range (N+1) ×ˢ range (W+1))
  let f (z : (ℕ×ℕ)×(ℕ×ℕ)) := ((z.1.1+z.1.2,z.2.1+z.2.2),code W z.1 z.2)
  have into : Set.MapsTo f S (↑T : Set _) := by
    intro z hz
    obtain ⟨h,j,i,l,a,b,d⟩ := scope z hz
    exact mem_product.mpr ⟨mem_product.mpr ⟨a,b⟩,code_range N W _ _ h j i l d⟩
  have inj : Set.InjOn f S := by
    intro z hz z' hz' e
    have k := congrArg (fun r : (ℕ×ℕ)×(ℕ×ℕ×ℕ) => decode r.1.1 r.1.2 r.2) e
    simpa only [f,recover W z.1 z.2 (scope z hz).1 (scope z hz).2.1,
      recover W z'.1 z'.2 (scope z' hz').1 (scope z' hz').2.1] using k
  apply (card_le_card_of_injOn f into inj).trans_eq
  simp only [T,card_product,card_range,Nat.card_Icc]
  rw [show u+w+1-u=w+1 by omega,show v+w+1-v=w+1 by omega]
  ring

end YoungWu
end

-- LatticeLayers
section
open Finset
open scoped Classical
namespace YoungWu

private def lower (v w x y J n : ℤ) := max (w*x) (n-v*(y+J+1))
private def upper (v w x y H n : ℤ) := min (w*(x+H)) (n-v*(y+1))

end YoungWu
end

-- AffineProgression
section
open Finset Real
open scoped Classical
namespace YoungWu

theorem hurwitz_interval_parameter_discrepancy (T : Finset ℤ) {a b : ℝ}
    (outer : ∀t∈T,a≤(t:ℝ) ∧ (t:ℝ)≤b)
    (inner : ∀t : ℤ,a<(t:ℝ) → (t:ℝ)<b → t∈T) :
    |(T.card:ℝ)-max 0 (b-a)|≤2 := by
  by_cases ab : a≤b
  · rw [max_eq_right (sub_nonneg.mpr ab),abs_le]
    have lo := Int.floor_le a;have hi := Int.floor_le b
    have lo' := Int.lt_floor_add_one a;have hi' := Int.lt_floor_add_one b
    have top : T⊆Icc ⌊a⌋ ⌊b⌋ := fun t h=>mem_Icc.mpr ⟨by exact_mod_cast lo.trans (outer t h).1,Int.le_floor.mpr (outer t h).2⟩
    have bot : Ioc ⌊a⌋ (⌊b⌋-1)⊆T := by
      intro t ht;obtain ⟨l,r⟩ := mem_Ioc.mp ht
      apply inner
      · exact Int.floor_lt.mp l
      · have u : (t:ℝ)<(⌊b⌋:ℝ) := by exact_mod_cast (show t<⌊b⌋ by omega)
        exact u.trans_le hi
    have f := Int.floor_le_floor ab
    have cnt := Int.card_Icc_of_le (a:=⌊a⌋) (b:=⌊b⌋) (show ⌊a⌋≤⌊b⌋+1 by omega)
    have cn : ((Icc ⌊a⌋ ⌊b⌋).card:ℝ)=(⌊b⌋:ℝ)+1-⌊a⌋ := by exact_mod_cast cnt
    have low : ⌊b⌋-1-⌊a⌋≤((Ioc ⌊a⌋ (⌊b⌋-1)).card:ℤ) := by rw [Int.card_Ioc];exact Int.self_le_toNat _
    have low' : (⌊b⌋:ℝ)-1-⌊a⌋≤((Ioc ⌊a⌋ (⌊b⌋-1)).card:ℝ) := by exact_mod_cast low
    have L : ((Ioc ⌊a⌋ (⌊b⌋-1)).card:ℝ)≤T.card := by exact_mod_cast card_le_card bot
    have U : (T.card:ℝ)≤(Icc ⌊a⌋ ⌊b⌋).card := by exact_mod_cast card_le_card top
    constructor <;> linarith only [hi,lo,hi',lo',L,U,low',cn]
  · have emp : T=∅ := eq_empty_iff_forall_notMem.mpr (fun t h=>ab ((outer t h).1.trans (outer t h).2))
    simp [emp,max_eq_left (sub_nonpos.mpr (le_of_not_ge ab))]

noncomputable def hurwitzDeterminantLower (k l n x y Y : ℝ) (s : Bool) :=
  max x ((n+(if s then -(k*Y) else k*y))/l)
noncomputable def hurwitzDeterminantUpper (k l n X y Y : ℝ) (s : Bool) :=
  min X ((n+(if s then -(k*y) else k*Y))/l)
noncomputable def hurwitzDeterminantLength (k l n : ℝ) (s : Bool) (x X y Y : ℝ) :=
  max 0 (hurwitzDeterminantUpper k l n X y Y s-hurwitzDeterminantLower k l n x y Y s)

theorem hurwitz_determinant_projection {k l n h j : ℝ} (kp : 0<k) (lp : 0<l) (s : Bool)
    (eq : l*h+(if s then k*j else -(k*j))=n) (x X y Y : ℝ) :
    let a := hurwitzDeterminantLower k l n x y Y s
    let b := hurwitzDeterminantUpper k l n X y Y s
    (x<h ∧ h≤X ∧ y<j ∧ j≤Y → a≤h ∧ h≤b) ∧
    (a<h ∧ h<b → x<h ∧ h≤X ∧ y<j ∧ j≤Y) := by
  dsimp only [hurwitzDeterminantLower,hurwitzDeterminantUpper]
  simp only [max_le_iff,le_min_iff,max_lt_iff,lt_min_iff,div_le_iff₀ lp,le_div_iff₀ lp,div_lt_iff₀ lp,lt_div_iff₀ lp]
  cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true] at eq ⊢
  all_goals
    constructor
    · rintro ⟨hx,hX,hy,hY⟩
      have low := mul_lt_mul_of_pos_left hy kp;have high := mul_le_mul_of_nonneg_left hY kp.le
      refine ⟨⟨hx.le,?_⟩,hX,?_⟩ <;> linarith only [eq,low,high]
    · rintro ⟨⟨hx,u⟩,hX,v⟩
      refine ⟨hx,hX.le,?_,?_⟩
      · apply lt_of_mul_lt_mul_left (a:=k) _ kp.le;linarith only [eq,u,v]
      · apply le_of_mul_le_mul_left (a:=k) _ kp;linarith only [eq,u,v]

end YoungWu
end

-- ScaledDeterminantLine
section
open Finset Real
open scoped Classical
namespace YoungWu


def hurwitzDetSign (s : Bool) (n : ℤ) := if s then n else -n

private theorem sign_twice (s : Bool) (n : ℤ) : hurwitzDetSign s (hurwitzDetSign s n)=n := by
  cases s <;> simp [hurwitzDetSign]

private theorem represent {u v i₀ j₀ i j m : ℤ} (up : 0<u) (co : IsCoprime u v)
    (base : v*i₀+u*j₀=m) (eq : v*i+u*j=m) :
    ∃ t : ℤ,i₀+u*t=i ∧ j₀-v*t=j := by
  have d : u∣v*(i-i₀) := ⟨j₀-j,by linear_combination eq-base⟩
  obtain ⟨t,q⟩ := co.dvd_of_dvd_mul_left d
  refine ⟨t,by omega,?_⟩
  apply mul_left_cancel₀ up.ne' (a:=u)
  linear_combination base-eq+v*q

private theorem int_window {d : ℕ} (dp : 0<d) (x X : ℕ) (i : ℤ) :
    (x:ℤ)<(d:ℤ)*i ∧ (d:ℤ)*i ≤ X ↔ 0 ≤ i ∧ i.toNat∈Ioc (x/d) (X/d) := by
  constructor
  · rintro ⟨l,r⟩
    have ip : 0 < i := by
      have h : 0<(d:ℤ)*i := (Int.natCast_nonneg x).trans_lt l
      exact pos_of_mul_pos_right h (Int.natCast_nonneg d)
    refine ⟨ip.le,mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul dp).mpr ?_,(Nat.le_div_iff_mul_le dp).mpr ?_⟩⟩
    · rw [mul_comm];exact_mod_cast (show (x:ℤ)<(d:ℤ)*i.toNat by rw [Int.toNat_of_nonneg ip.le];exact l)
    · rw [mul_comm];exact_mod_cast (show (d:ℤ)*i.toNat ≤ X by rw [Int.toNat_of_nonneg ip.le];exact r)
  · rintro ⟨ip,m⟩;obtain ⟨l,r⟩ := mem_Ioc.mp m
    have q := (Nat.div_lt_iff_lt_mul dp).mp l;have q' := (Nat.le_div_iff_mul_le dp).mp r
    rw [←Int.toNat_of_nonneg ip,mul_comm (d:ℤ)]
    exact ⟨by exact_mod_cast q,by exact_mod_cast q'⟩

noncomputable def hurwitzReducedDeterminantPoints (u v d e : ℕ) (m : ℤ) (s : Bool) (x X y Y : ℕ) :=
  ((Ioc (x/d) (X/d))×ˢ(Ioc (y/e) (Y/e))).filter
    (fun z=>(v:ℤ)*z.1+(u:ℤ)*hurwitzDetSign s z.2=m)

theorem hurwitz_scaled_determinant_length {u v d e g : ℕ} (up : 0<u) (vp : 0<v) (dp : 0<d)
    (ep : 0<e) (gp : 0<g) (cop : u.Coprime v) (m : ℤ) (s : Bool) (x X y Y : ℕ) :
    let k := d*u*g
    let l := e*v*g
    let n := ((d*e*g:ℕ):ℤ)*m
    |((hurwitzReducedDeterminantPoints u v d e m s x X y Y).card:ℝ)-
      hurwitzDeterminantLength k l n s x X y Y/((d:ℝ)*u)| ≤ 2 := by
  intro k l n
  have ui : (0:ℤ)<u := by exact_mod_cast up
  obtain ⟨i₀,j₀,_,_,base⟩ := layer_solution ui cop.isCoprime 0 m
  let i (t : ℤ) := i₀+(u:ℤ)*t
  let j (t : ℤ) := hurwitzDetSign s (j₀-(v:ℤ)*t)
  let h (t : ℤ) := (d:ℤ)*i t
  let r (t : ℤ) := (e:ℤ)*j t
  let W (t : ℤ) := (x:ℤ)<h t ∧ h t ≤ X ∧ (y:ℤ)<r t ∧ r t ≤ Y
  let a := hurwitzDeterminantLower k l n x y Y s
  let b := hurwitzDeterminantUpper k l n X y Y s
  let step := (d:ℝ)*u
  let z₀ := (d:ℝ)*i₀
  let lo := (a-z₀)/step
  let hi := (b-z₀)/step
  let T := (Icc ⌊lo⌋ ⌊hi⌋).filter W
  have sp : 0<step := mul_pos (Nat.cast_pos.mpr dp) (Nat.cast_pos.mpr up)
  have hval (t : ℤ) : (h t:ℝ)=z₀+step*t := by dsimp [h,i,z₀,step];push_cast;ring
  have vals (t : ℤ) : (v:ℤ)*i t+(u:ℤ)*hurwitzDetSign s (j t)=m := by
    dsimp only [i,j];rw [sign_twice];linear_combination base
  have line (t : ℤ) : (l:ℝ)*(h t:ℝ)+(if s then (k:ℝ)*(r t:ℝ) else -((k:ℝ)*(r t:ℝ)))=(n:ℝ) := by
    have v' := congrArg (fun z : ℤ=>(z:ℝ)) (vals t)
    dsimp only [k,l,n,h,r]
    cases s <;> simp only [hurwitzDetSign,Bool.false_eq_true,ite_false,ite_true] at v' ⊢ <;>
      push_cast at v' ⊢ <;> linear_combination (d:ℝ)*e*g*v'
  have kp : (0:ℝ)<k := by dsimp [k];positivity
  have lp : (0:ℝ)<l := by dsimp [l];positivity
  have outer (t : ℤ) (m : W t) : lo ≤ (t:ℝ) ∧ (t:ℝ) ≤ hi := by
    obtain ⟨hx,hX,jy,jY⟩ := m
    have bnd := (hurwitz_determinant_projection kp lp s (line t) x X y Y).1
      ⟨by exact_mod_cast hx,by exact_mod_cast hX,by exact_mod_cast jy,by exact_mod_cast jY⟩
    change a ≤ (h t:ℝ) ∧ (h t:ℝ) ≤ b at bnd;rw [hval] at bnd
    exact ⟨(div_le_iff₀ sp).mpr (by linarith only [bnd.1]),(le_div_iff₀ sp).mpr (by linarith only [bnd.2])⟩
  have inner (t : ℤ) (t0 : lo<(t:ℝ)) (t1 : (t:ℝ)<hi) : W t := by
    have m0 := (div_lt_iff₀ sp).mp t0;have m1 := (lt_div_iff₀ sp).mp t1
    have bnd := (hurwitz_determinant_projection kp lp s (line t) x X y Y).2
      (show a<(h t:ℝ) ∧ (h t:ℝ)<b by rw [hval];constructor <;> linarith only [m0,m1])
    obtain ⟨hx,hX,jy,jY⟩ := bnd
    exact ⟨by exact_mod_cast hx,by exact_mod_cast hX,by exact_mod_cast jy,by exact_mod_cast jY⟩
  have inT (t : ℤ) : t∈T ↔ W t := by
    apply mem_filter.trans;constructor
    · exact And.right
    · intro m;obtain ⟨l,r⟩ := outer t m
      exact ⟨mem_Icc.mpr ⟨by exact_mod_cast (Int.floor_le lo).trans l,Int.le_floor.mpr r⟩,m⟩
  let P := hurwitzReducedDeterminantPoints u v d e m s x X y Y
  let f (t : ℤ) := ((i t).toNat,(j t).toNat)
  have facts (t : ℤ) (mt : t∈T) :
      (0 ≤ i t ∧ (i t).toNat∈Ioc (x/d) (X/d)) ∧ (0 ≤ j t ∧ (j t).toNat∈Ioc (y/e) (Y/e)) := by
    obtain ⟨a,b,c,d'⟩ := (inT t).mp mt
    exact ⟨(int_window dp x X (i t)).mp ⟨a,b⟩,(int_window ep y Y (j t)).mp ⟨c,d'⟩⟩
  have equal : T.card=P.card := by
    apply card_nbij f
    · intro t mt;obtain ⟨⟨i0,wi⟩,j0,wj⟩ := facts t mt
      refine mem_filter.mpr ⟨mem_product.mpr ⟨wi,wj⟩,?_⟩
      dsimp only [f];rw [Int.toNat_of_nonneg i0,Int.toNat_of_nonneg j0];exact vals t
    · intro t mt r mr eq
      have E := congrArg (fun z : ℕ×ℕ=>(z.1:ℤ)) eq
      dsimp only [f] at E;rw [Int.toNat_of_nonneg (facts t mt).1.1,Int.toNat_of_nonneg (facts r mr).1.1] at E
      exact mul_left_cancel₀ ui.ne' (add_left_cancel E)
    · intro z mz
      obtain ⟨w,lev⟩ := mem_filter.mp mz;obtain ⟨ww,vv⟩ := mem_product.mp w
      obtain ⟨t,ht,jt⟩ := represent ui cop.isCoprime base lev
      have ir : i t=(z.1:ℤ) := ht
      have jr : j t=(z.2:ℤ) := (congrArg (hurwitzDetSign s) jt).trans (sign_twice s _)
      refine ⟨t,(inT t).mpr ?_,?_⟩
      · have f1 := (int_window dp x X (z.1:ℤ)).mpr ⟨Int.natCast_nonneg _,by simpa only [Int.toNat_natCast] using ww⟩
        have f2 := (int_window ep y Y (z.2:ℤ)).mpr ⟨Int.natCast_nonneg _,by simpa only [Int.toNat_natCast] using vv⟩
        dsimp only [W,h,r];rw [ir,jr];exact ⟨f1.1,f1.2,f2⟩
      · dsimp only [f];rw [ir,jr,Int.toNat_natCast,Int.toNat_natCast]
  have count := hurwitz_interval_parameter_discrepancy T (fun t ht=>outer t ((inT t).mp ht))
    (fun t l r=>(inT t).mpr (inner t l r))
  have length : max 0 (hi-lo)=hurwitzDeterminantLength k l n s x X y Y/step := by
    dsimp only [hi,lo,hurwitzDeterminantLength];change max 0 ((b-z₀)/step-(a-z₀)/step)=max 0 (b-a)/step
    rw [←sub_div,show b-z₀-(a-z₀)=b-a by ring,←max_div_div_right sp.le,zero_div]
  rw [equal,length] at count
  exact count

end YoungWu
end

-- DeterminantPhysical
section
open Finset
open scoped Classical
namespace YoungWu

def hurwitzDeterminantForm (k l : ℕ) (s : Bool) (h j : ℕ) : ℤ :=
  (l:ℤ)*h+(k:ℤ)*hurwitzDetSign s j

def hurwitzPrimitiveDeterminantPoints (k l : ℕ) (n : ℤ) (s : Bool) (x X y Y : ℕ) : Finset (ℕ×ℕ) :=
  (((Ioc x X).filter (fun h=>h.Coprime k))×ˢ((Ioc y Y).filter (fun j=>j.Coprime l))).filter
    (fun z=>hurwitzDeterminantForm k l s z.1 z.2=n)

private theorem divisor_layer {p k l d e : ℕ} (hp : p.Prime) (uk : ¬p∣k) (ul : ¬p∣l)
    (kp : 0<k) (lp : 0<l) (dk : d∣k) (el : e∣l) (n : ℤ) (s : Bool) (x X y Y : ℕ) :
    let g := (k/d).gcd (l/e)
    let L := hurwitzDeterminantLength k l (((p:ℤ)*n:ℤ):ℝ) s x X y Y
    |(∑ h∈Ioc (x/d) (X/d),∑ j∈Ioc (y/e) (Y/e),
        if hurwitzDeterminantForm k l s (d*h) (e*j)=(p:ℤ)*n then (1:ℝ) else 0)-
      (if d*e*g∣n.natAbs then (g:ℝ)*L/k else 0)| ≤ 2 := by
  intro g L
  let u := k/d/g
  let v := l/e/g
  let D := d*e*g
  have dp := Nat.pos_of_dvd_of_pos dk kp
  have ep := Nat.pos_of_dvd_of_pos el lp
  have kdp := Nat.div_pos (Nat.le_of_dvd kp dk) dp
  have lep := Nat.div_pos (Nat.le_of_dvd lp el) ep
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ kdp
  have up : 0<u := Nat.div_gcd_pos_of_pos_left _ kdp
  have vp : 0<v := Nat.div_gcd_pos_of_pos_right _ lep
  have dg : 0<D := Nat.mul_pos (Nat.mul_pos dp ep) gp
  have ku : d*u*g=k := by rw [mul_assoc];dsimp only [u];rw [Nat.div_mul_cancel (Nat.gcd_dvd_left ..),Nat.mul_div_cancel' dk]
  have lv : e*v*g=l := by rw [mul_assoc];dsimp only [v];rw [Nat.div_mul_cancel (Nat.gcd_dvd_right ..),Nat.mul_div_cancel' el]
  have f (h j : ℕ) : hurwitzDeterminantForm k l s (d*h) (e*j)=
      (D:ℤ)*((v:ℤ)*h+(u:ℤ)*hurwitzDetSign s j) := by
    unfold hurwitzDeterminantForm
    rw [←ku,←lv];dsimp only [D];cases s <;> simp [hurwitzDetSign] <;> ring
  by_cases compat : D∣n.natAbs
  · have dc : (D:ℤ)∣n := Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using compat)
    obtain ⟨m,hm⟩ := dc
    have eq : (p:ℤ)*n=(D:ℤ)*((p:ℤ)*m) := by rw [hm];ring
    have hit (h j : ℕ) : hurwitzDeterminantForm k l s (d*h) (e*j)=(p:ℤ)*n ↔
        (v:ℤ)*h+(u:ℤ)*hurwitzDetSign s j=(p:ℤ)*m := by
      rw [f,eq];exact mul_right_inj' (by exact_mod_cast dg.ne')
    have cnt := hurwitz_scaled_determinant_length up vp dp ep gp
      (Nat.coprime_div_gcd_div_gcd gp) ((p:ℤ)*m) s x X y Y
    dsimp only at cnt
    rw [ku,lv,←eq] at cnt
    have rate : (g:ℝ)*L/k=L/((d:ℝ)*u) := by
      have rku : (d:ℝ)*u*g=k := by exact_mod_cast ku
      rw [←rku];field_simp
    rw [ite_eq_left compat,rate]
    simp_rw [hit]
    rw [←sum_product (f:=fun z : ℕ×ℕ =>if (v:ℤ)*z.1+(u:ℤ)*hurwitzDetSign s z.2=(p:ℤ)*m then (1:ℝ) else 0),←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact cnt
  · rw [ite_eq_right compat]
    have miss (h j : ℕ) : hurwitzDeterminantForm k l s (d*h) (e*j)≠(p:ℤ)*n := by
      intro eq
      have dvd : (D:ℤ)∣(p:ℤ)*n := ⟨_,eq.symm.trans (f h j)⟩
      apply compat
      apply (hurwitz_determinant_conductor_dvd hp uk ul dk el).mp
      simpa only [Int.natAbs_natCast,Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr dvd
    simp [miss]

theorem hurwitz_primitive_determinant_prefix {p k l : ℕ} (hp : p.Prime) (uk : ¬p∣k) (ul : ¬p∣l)
    (kp : 0<k) (lp : 0<l) (n : ℤ) (s : Bool) (x X y Y : ℕ) :
    |((hurwitzPrimitiveDeterminantPoints k l ((p:ℤ)*n) s x X y Y).card:ℝ)-
      hurwitzDeterminantDensity n.natAbs k l*hurwitzDeterminantLength k l (((p:ℤ)*n:ℤ):ℝ) s x X y Y/k|
      ≤ 2*(k.divisors.card:ℝ)*l.divisors.card := by
  let L := hurwitzDeterminantLength k l (((p:ℤ)*n:ℤ):ℝ) s x X y Y
  let f (h j : ℕ) : ℝ := if hurwitzDeterminantForm k l s h j=(p:ℤ)*n then 1 else 0
  have cnt : ((hurwitzPrimitiveDeterminantPoints k l ((p:ℤ)*n) s x X y Y).card:ℝ)=
      ∑ h∈(Ioc x X).filter (fun h=>h.Coprime k),∑ j∈(Ioc y Y).filter (fun j=>j.Coprime l),f h j := by
    rw [←sum_product (f:=fun z : ℕ×ℕ =>f z.1 z.2)];dsimp only [f]
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one];rfl
  rw [cnt,hurwitz_primitive_rectangle_moebius kp lp]
  change |_-hurwitzDeterminantDensity n.natAbs k l*L/k| ≤ _
  unfold hurwitzDeterminantDensity
  simp_rw [sum_mul,sum_div]
  rw [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  trans ∑ _d∈k.divisors,∑ _e∈l.divisors,(2:ℝ)
  · apply sum_le_sum;intro d hd
    rw [←sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum;intro e he
    let g := (k/d).gcd (l/e)
    let c := (ArithmeticFunction.moebius d:ℝ)*(ArithmeticFunction.moebius e:ℝ)
    let r := ∑ h∈Ioc (x/d) (X/d),∑ j∈Ioc (y/e) (Y/e),f (d*h) (e*j)
    have h := divisor_layer hp uk ul kp lp (Nat.mem_divisors.mp hd).1 (Nat.mem_divisors.mp he).1 n s x X y Y
    have md : |(ArithmeticFunction.moebius d:ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d)
    have me : |(ArithmeticFunction.moebius e:ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=e)
    have mc : |c| ≤ 1 := by dsimp only [c];rw [abs_mul];simpa using mul_le_mul md me (abs_nonneg _) zero_le_one
    change |c*r-(if d*e*g∣n.natAbs then c*g else 0)*L/k| ≤ (2:ℝ)
    have dec : (if d*e*g∣n.natAbs then c*(g:ℝ) else 0)*L/k=
        c*(if d*e*g∣n.natAbs then (g:ℝ)*L/k else 0) := by split_ifs <;> ring
    rw [dec,←mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) mc).trans h
  · apply le_of_eq;simp only [sum_const,nsmul_eq_mul];ring

end YoungWu
end

-- CollisionDivisorCap
section
open Finset
open scoped Classical
namespace YoungWu

open private reduced_ne ray_congruence from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers

theorem hurwitz_cross_common_factor_cap {p A B D : ℕ} [Fact p.Prime]
    (a : 0<A) (b : 0<B) (ne : A≠B) (cop : p.Coprime D) (da : D∣A) (db : D∣B)
    (s : Bool) (eq : (A:ZMod p)=(if s then -(B:ZMod p) else B)) :
    p*D≤A+B := by
  let n : ℤ := (A:ℤ)-(if s then -(B:ℤ) else B)
  have pm : (p:ℤ)∣n := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    cases s <;> simp [n] at eq ⊢ <;> linear_combination eq
  have dm : (D:ℤ)∣n := by
    have a' : (D:ℤ)∣(A:ℤ) := by exact_mod_cast da
    have b' : (D:ℤ)∣(B:ℤ) := by exact_mod_cast db
    cases s <;> simp only [n,Bool.false_eq_true,ite_false,ite_true,sub_neg_eq_add]
    · exact dvd_sub a' b'
    · exact dvd_add a' b'
  have pn : p∣n.natAbs := by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr pm
  have dn : D∣n.natAbs := by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr dm
  have z : n≠0 := by
    cases s <;> simp [n] <;> omega
  apply (Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr z)) (cop.mul_dvd_of_dvd_of_dvd pn dn)).trans
  have sum := Int.natAbs_sub_le (A:ℤ) (if s then -(B:ℤ) else B)
  cases s <;> simpa [n] using sum

theorem hurwitz_moebius_collision_cap {p h k j l d e : ℕ} [Fact p.Prime]
    (hp : 0<h) (kp : 0<k) (jp : 0<j) (lp : 0<l)
    (uk : ¬p∣k) (ul : ¬p∣l) (dh : d∣h) (dk : d∣k) (ej : e∣j) (el : e∣l)
    (ne : h*l≠j*k) (s : Bool) (eq : ((h*l:ℕ):ZMod p)=(if s then -((j*k:ℕ):ZMod p) else ((j*k:ℕ):ZMod p))) :
    p*(d*e*Nat.gcd (k/d) (l/e))≤h*l+j*k := by
  let g := Nat.gcd (k/d) (l/e)
  have gu : g∣k/d := Nat.gcd_dvd_left ..;have gv : g∣l/e := Nat.gcd_dvd_right ..
  have gd : g∣k := gu.trans ⟨d,(Nat.div_mul_cancel dk).symm⟩
  have nz : p.Coprime (d*e*g) := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr (by
    intro q
    rcases (Fact.out : p.Prime).dvd_mul.mp q with w|w
    · rcases (Fact.out : p.Prime).dvd_mul.mp w with v|v
      · exact uk (v.trans dk)
      · exact ul (v.trans el)
    · exact uk (w.trans gd))
  have side {a x b m n : ℕ} (xm : m∣x) (bn : n∣b) (gb : a∣b/n) : m*n*a∣x*b := by
    obtain ⟨x',rfl⟩ := xm
    obtain ⟨y',yy⟩ := gb
    have hb : b=a*y'*n := (Nat.div_mul_cancel bn).symm.trans (congrArg (·*n) yy)
    exact ⟨x'*y',by rw [hb];ring⟩
  apply hurwitz_cross_common_factor_cap (Nat.mul_pos hp lp) (Nat.mul_pos jp kp) ne nz (side dh el gv) _ s eq
  simpa only [Nat.mul_comm e d] using side ej dk gu

theorem hurwitz_distinct_ray_gcd_cap {p N : ℕ} [Fact p.Prime] {x y : ℕ×ℕ}
    (hx : x∈hurwitzUnitRays p N) (hy : y∈hurwitzUnitRays p N) (ne : x≠y)
    (s t : Bool) (eq : hurwitzSignedRayResidue p (x,s)=hurwitzSignedRayResidue p (y,t)) :
    p*Nat.gcd x.2 y.2≤x.1*y.2+y.1*x.2 := by
  obtain ⟨h,k,_,_⟩ := hurwitz_second_ray_facts (mem_filter.mp hx).1
  obtain ⟨j,l,_,_⟩ := hurwitz_second_ray_facts (mem_filter.mp hy).1
  have uk : ¬p∣x.2 := fun v=>(mem_filter.mp hx).2.2 ((ZMod.natCast_eq_zero_iff ..).mpr v)
  have ul : ¬p∣y.2 := fun v=>(mem_filter.mp hy).2.2 ((ZMod.natCast_eq_zero_iff ..).mpr v)
  have r := hurwitz_moebius_collision_cap j l h k ul uk (one_dvd _) (one_dvd _) (one_dvd _) (one_dvd _)
    (reduced_ne (mem_filter.mp hx).1 (mem_filter.mp hy).1 ne).symm (s.xor t) (ray_congruence hx hy s t eq)
  simpa [Nat.gcd_comm y.2 x.2,add_comm] using r

end YoungWu
end

-- TruncatedCollisionSieve
section
open Finset
open scoped Classical
namespace YoungWu

noncomputable def hurwitzDistinctLinearWeight {R : Type*} [Zero R] (p k l : ℕ) (s : Bool)
    (f : ℕ→ℕ→R) (h j : ℕ) : R :=
  if h*l≠j*k ∧ ((h*l:ℕ):ZMod p)=(if s then -((j*k:ℕ):ZMod p) else ((j*k:ℕ):ZMod p))
  then f h j else 0

end YoungWu
end

-- TruncatedDivisorBudget
section
open Finset Real
open scoped Classical
namespace YoungWu

private theorem invsum (N : ℕ) : (∑ i∈Icc 1 N,(i:ℝ)⁻¹)≤1+log N := by
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log N

private theorem mult_card (K D : ℕ) (dp : 0<D) :
    (((Ioc 0 K).filter (fun k=>D∣k)).card:ℝ)≤(K:ℝ)/D := by
  have h := hurwitz_divisor_window dp 0 K (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one,Nat.zero_div,Nat.card_Ioc,Nat.sub_zero] at h
  rw [h];apply (le_div_iff₀ (Nat.cast_pos.mpr dp)).mpr;exact_mod_cast Nat.div_mul_le_self K D

theorem hurwitz_truncated_divisor_gcd_budget (K L R : ℕ) (S : Finset ((ℕ×ℕ)×(ℕ×ℕ)))
    (scope : ∀ z∈S,0<z.1.1 ∧ z.1.1≤K ∧ 0<z.1.2 ∧ z.1.2≤L ∧ z.2.1∣z.1.1 ∧ z.2.2∣z.1.2 ∧
      z.2.1*z.2.2*Nat.gcd (z.1.1/z.2.1) (z.1.2/z.2.2)≤R) :
    (∑ z∈S,(Nat.gcd (z.1.1/z.2.1) (z.1.2/z.2.2):ℝ))≤(K:ℝ)*L*(1+log R)^3 := by
  let I := Icc 1 R
  let g (z : (ℕ×ℕ)×(ℕ×ℕ)) := Nat.gcd (z.1.1/z.2.1) (z.1.2/z.2.2)
  let f (z : (ℕ×ℕ)×(ℕ×ℕ)) := (z.2.1,z.2.2,g z)
  let T := I×ˢ(I×ˢI)
  have into (z : _) (hz : z∈S) : f z∈T := by
    obtain ⟨kp,_,lp,_,dk,el,cap⟩ := scope z hz
    have dp := Nat.pos_of_dvd_of_pos dk kp
    have ep := Nat.pos_of_dvd_of_pos el lp
    have gp : 0<g z := Nat.gcd_pos_of_pos_left _ (Nat.div_pos (Nat.le_of_dvd kp dk) dp)
    change z.2.1*z.2.2*g z≤R at cap
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨dp,(Nat.le_mul_of_pos_right _ ep).trans ((Nat.le_mul_of_pos_right _ gp).trans cap)⟩,
      mem_product.mpr ⟨mem_Icc.mpr ⟨ep,(Nat.le_mul_of_pos_left _ dp).trans ((Nat.le_mul_of_pos_right _ gp).trans cap)⟩,
      mem_Icc.mpr ⟨gp,(Nat.le_mul_of_pos_left _ (Nat.mul_pos dp ep)).trans cap⟩⟩⟩
  have row (a : ℕ×ℕ×ℕ) (ha : a∈T) :
      (∑ z∈S.filter (fun z=>f z=a),(g z:ℝ))≤(K:ℝ)*L*(a.1:ℝ)⁻¹*(a.2.1:ℝ)⁻¹*(a.2.2:ℝ)⁻¹ := by
    let Q := S.filter (fun z=>f z=a)
    let X := (Ioc 0 K).filter (fun k=>a.1*a.2.2∣k)
    let Y := (Ioc 0 L).filter (fun l=>a.2.1*a.2.2∣l)
    obtain ⟨d,eg⟩ := mem_product.mp ha
    obtain ⟨e,v⟩ := mem_product.mp eg
    have dp : 0<a.1 := (mem_Icc.mp d).1
    have ep : 0<a.2.1 := (mem_Icc.mp e).1
    have gp : 0<a.2.2 := (mem_Icc.mp v).1
    have eqs {z : _} (zq : z∈Q) : z.2.1=a.1 ∧ z.2.2=a.2.1 ∧ g z=a.2.2 := by
      have h := (mem_filter.mp zq).2
      exact ⟨congrArg Prod.fst h,congrArg (fun b : ℕ×ℕ×ℕ=>b.2.1) h,congrArg (fun b : ℕ×ℕ×ℕ=>b.2.2) h⟩
    have m {D G k : ℕ} (dv : D∣k) (gv : G∣k/D) : D*G∣k := by
      obtain ⟨x,hx⟩ := gv
      exact ⟨x,by rw [Nat.mul_assoc,←hx,Nat.mul_div_cancel' dv]⟩
    have maps (z : _) (hz : z∈Q) : z.1∈X×ˢY := by
      obtain ⟨kp,kl,lp,ll,dk,el,_⟩ := scope z (mem_filter.mp hz).1
      obtain ⟨d',e',v'⟩ := eqs hz
      apply mem_product.mpr
      dsimp only [X,Y]
      rw [←d',←e',←v']
      exact ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨kp,kl⟩,m dk (Nat.gcd_dvd_left ..)⟩,
        mem_filter.mpr ⟨mem_Ioc.mpr ⟨lp,ll⟩,m el (Nat.gcd_dvd_right ..)⟩⟩
    have inj : Set.InjOn Prod.fst Q := fun x hx y hy xy =>
      Prod.ext xy (Prod.ext ((eqs hx).1.trans (eqs hy).1.symm) ((eqs hx).2.1.trans (eqs hy).2.1.symm))
    have count := card_le_card_of_injOn Prod.fst maps inj
    rw [card_product] at count
    have c : (Q.card:ℝ)≤(X.card:ℝ)*Y.card := by exact_mod_cast count
    have x := mult_card K (a.1*a.2.2) (Nat.mul_pos dp gp)
    have y := mult_card L (a.2.1*a.2.2) (Nat.mul_pos ep gp)
    change (X.card:ℝ)≤_ at x;change (Y.card:ℝ)≤_ at y
    have bd := c.trans (mul_le_mul x y (Nat.cast_nonneg _) (by positivity))
    change (∑ z∈Q,(g z:ℝ))≤_
    rw [sum_congr rfl (fun z hz=>congrArg (fun n : ℕ=>(n:ℝ)) (eqs hz).2.2),sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right bd (Nat.cast_nonneg a.2.2)).trans_eq
    push_cast
    field_simp [Nat.cast_ne_zero.mpr gp.ne']
  change (∑ z∈S,(g z:ℝ))≤_
  rw [←sum_fiberwise_of_maps_to (t:=T) into (fun z=>(g z:ℝ))]
  apply (sum_le_sum row).trans
  let H := ∑ i∈I,(i:ℝ)⁻¹
  have exactSum : (∑ a∈T,(K:ℝ)*L*(a.1:ℝ)⁻¹*(a.2.1:ℝ)⁻¹*(a.2.2:ℝ)⁻¹)=(K:ℝ)*L*H^3 := by
    dsimp only [T]
    simp only [sum_product,←mul_sum]
    dsimp only [H]
    simp only [←sum_mul,←mul_sum]
    ring
  rw [exactSum]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg (fun _ _=>by positivity)) (invsum R) 3) (by positivity)

end YoungWu
end

-- DeterminantPositivity
section
open Real Finset
namespace YoungWu

theorem hurwitz_determinant_density_nonneg (n k l : ℕ) : 0≤hurwitzDeterminantDensity n k l := by
  rcases Nat.eq_zero_or_pos k with rfl|kp
  · simp [hurwitzDeterminantDensity]
  rcases Nat.eq_zero_or_pos l with rfl|lp
  · simp [hurwitzDeterminantDensity]
  obtain ⟨p,large,hp⟩:=Nat.exists_infinite_primes (k+l+1)
  have uk : ¬p∣k:=Nat.not_dvd_of_pos_of_lt kp (by omega)
  have ul : ¬p∣l:=Nat.not_dvd_of_pos_of_lt lp (by omega)
  let density:=hurwitzDeterminantDensity n k l
  let E:=2*(k.divisors.card:ℝ)*l.divisors.card
  let z:=p*n
  have k1 : (1:ℝ)≤k := by exact_mod_cast kp
  have l1 : (1:ℝ)≤l := by exact_mod_cast lp
  have l0:=zero_lt_one.trans_le l1
  have k0:=zero_lt_one.trans_le k1
  have each (T : ℕ) : -density*T≤E := by
    let X:=z+k*T
    have est:=hurwitz_primitive_determinant_prefix hp uk ul kp lp (n:ℤ) false z X 0 (l*X)
    have low : (z:ℝ)/l≤z := div_le_self (Nat.cast_nonneg _) l1
    have high : (X:ℝ)≤((z:ℝ)+k*((l:ℝ)*X))/l := by
      rw [le_div_iff₀ l0]
      nlinarith only [mul_le_mul_of_nonneg_right k1 (show 0≤(l:ℝ)*X by positivity),Nat.cast_nonneg (α:=ℝ) z]
    have len : hurwitzDeterminantLength k l (z:ℝ) false z X 0 (l*X:ℕ)= (k:ℝ)*T := by
      simp only [hurwitzDeterminantLength,hurwitzDeterminantUpper,hurwitzDeterminantLower,Bool.false_eq_true,
        ite_false,Nat.cast_mul,mul_zero,add_zero,min_eq_left high,max_eq_left low]
      change max 0 (↑(z+k*T:ℕ)-(z:ℝ))=_
      push_cast;rw [add_sub_cancel_left,max_eq_right (by positivity)]
    simp only [Int.natAbs_natCast,Int.cast_mul,Int.cast_natCast,Nat.cast_zero] at est
    have prod : (p:ℝ)*n=z := by dsimp only [z];push_cast;rfl
    rw [prod,len,show hurwitzDeterminantDensity n k l*((k:ℝ)*T)/k=density*T by dsimp [density];field_simp] at est
    have h:=(abs_le.mp est).2
    dsimp only [E];linarith only [h,Nat.cast_nonneg (α:=ℝ) (hurwitzPrimitiveDeterminantPoints k l ((p:ℤ)*n) false z X 0 (l*X)).card]
  by_contra! neg
  have h : 0< -density := neg_pos.mpr neg
  obtain ⟨T,ht⟩:=exists_nat_gt (E/(-density))
  exact (not_lt_of_ge (each T)) (by simpa only [mul_comm (T:ℝ)] using (div_lt_iff₀ h).mp ht)

end YoungWu
end

-- OppositeDoubleTransform
section
open Finset Complex Fkm2014Kl
namespace YoungWu
open private long_collect_indicator long_physical_collect from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part010PowerWindow
open private range_residue_sum from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers

noncomputable def hurwitzOppositePrimitiveRow {p : ℕ} [Fact p.Prime] (a : (ZMod p)ˣ)
    (X Y : Finset ℕ) (v w : ℕ→ℂ) (m u : ℕ) : ℂ :=
  (∑ h∈X,∑ b∈Y,if (h:ZMod p)*(b:ZMod p)=(a:ZMod p)*(m:ZMod p)*u then v h*w b else 0)-
  ((p:ℂ)-1)⁻¹*(∑ h∈X,v h)*(∑ b∈Y,w b)

theorem hurwitz_opposite_double_transform {p : ℕ} [Fact p.Prime] (a : (ZMod p)ˣ)
    (I J X Y : Finset ℕ) (f g v w : ℕ→ℂ)
    (hi : ∀ m∈I,(m:ZMod p)≠0) (hj : ∀ u∈J,(u:ZMod p)≠0)
    (hx : ∀ h∈X,(h:ZMod p)≠0) (hy : ∀ b∈Y,(b:ZMod p)≠0) :
    let F:=ZMod.dft (oppositeResidueWeight (p:=p) X v)
    let G:=ZMod.dft (oppositeResidueWeight (p:=p) Y w)
    (p:ℂ)^2*(∑ m∈I,∑ u∈J,f m*g u*hurwitzOppositePrimitiveRow a X Y v w m u)=
     ∑ m∈I,∑ u∈J,∑ r∈Ico 1 p,∑ s∈Ico 1 p,
      f m*g u*(F (r:ZMod p)*G (s:ZMod p))*
       (((Real.sqrt (p:ℝ):ℝ):ℂ)*normKl p ((a:ZMod p)*(m:ZMod p)*(u:ZMod p)*(r:ZMod p)*(s:ZMod p))-
          ((p:ℂ)-1)⁻¹) := by
  intro F G
  have total (T : Finset ℕ) (b : ℕ→ℂ) (h : ∀ n∈T,(n:ZMod p)≠0) :
      (∑ x : (ZMod p)ˣ,oppositeResidueWeight T b (x:ZMod p))=∑ n∈T,b n := by
    simpa only [mul_one] using long_physical_collect T b h (fun _ => 1)
  have pp : 0<p := (Fact.out : Nat.Prime p).pos
  have root : ((Real.sqrt (p:ℝ):ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr pp)).ne'
  have nonzero (n : ℕ) (hn : n∈Ico 1 p) : (n:ZMod p)≠0 := by
    intro z;have eq:=congrArg ZMod.val z
    simp only [ZMod.val_natCast,ZMod.val_zero,Nat.mod_eq_of_lt (mem_Ico.mp hn).2] at eq
    have := (mem_Ico.mp hn).1;omega
  have remove_axis (z : ZMod p→ℂ) (hz : z 0=0) : (∑ r,z r)=∑ r∈Ico 1 p,z (r:ZMod p) := by
    rw [←range_residue_sum,←Nat.Ico_zero_eq_range,←Finset.sum_Ico_consecutive _ (by omega : 0≤1) pp]
    simp [hz]
  rw [mul_sum];apply sum_congr rfl;intro m hm
  rw [mul_sum];apply sum_congr rfl;intro u hu
  let c : (ZMod p)ˣ:=a*(Units.mk0 (m:ZMod p) (hi m hm))*(Units.mk0 (u:ZMod p) (hj u hu))
  have cv : (c:ZMod p)=(a:ZMod p)*(m:ZMod p)*u := rfl
  have tr:=long_factor_centered_transform c (oppositeResidueWeight X v) (oppositeResidueWeight Y w)
  have sz : (Fintype.card (ZMod p)ˣ:ℂ)=(p:ℂ)-1 := by
    simpa [longFactorUnitSum] using long_factor_unit_character (0:ZMod p)
  rw [long_collect_indicator c X Y v w hx,sz,total X v hx,total Y w hy] at tr
  change (∑ r,∑ s,F r*G s*longFactorKernel c r s)=(p:ℂ)^2*hurwitzOppositePrimitiveRow a X Y v w m u at tr
  rw [mul_left_comm,←tr]
  rw [remove_axis (fun r=>∑ s,F r*G s*longFactorKernel c r s) (by simp only [(long_factor_kernel_axes c _).2,mul_zero,sum_const_zero]),mul_sum]
  apply sum_congr rfl;intro r hr
  rw [remove_axis (fun s=>F r*G s*longFactorKernel c r s) (by rw [(long_factor_kernel_axes c _).1,mul_zero]),mul_sum]
  apply sum_congr rfl;intro s hs
  rw [long_factor_kernel_trace c (nonzero r hr) (nonzero s hs),cv,hard_fkm_actual_trace]
  field_simp [root]

end YoungWu
end

-- OppositePackets
section
open Finset Real
namespace YoungWu

def hurwitzOppositeSign {p : ℕ} (neg : Bool) : ZMod p := if neg then -1 else 1

def hurwitzOppositeHalf (p : ℕ) (neg : Bool) := if neg then p-(p/2+1) else p/2
def hurwitzOppositePacketCap (p j : ℕ) := min p (2^(j+1))
def hurwitzOppositePacket (p : ℕ) (neg : Bool) (j : ℕ) :=
  (Icc 1 (hurwitzOppositeHalf p neg)).filter (fun n=>Nat.log 2 n=j)

theorem hurwitz_opposite_packet_sum {p : ℕ} [NeZero p] (f : ZMod p→ℂ) :
    (∑ n∈Ico 1 p,f (n:ZMod p))=
    ∑ a : Bool,∑ j∈range (Nat.log 2 p+1),∑ n∈hurwitzOppositePacket p a j,f (hurwitzOppositeSign a*(n:ZMod p)) := by
  have pp:=NeZero.pos p
  have part (b : Bool) :
      (∑ n∈Icc 1 (hurwitzOppositeHalf p b),f (hurwitzOppositeSign b*(n:ZMod p)))=∑ j∈range (Nat.log 2 p+1),∑ n∈hurwitzOppositePacket p b j,f (hurwitzOppositeSign b*(n:ZMod p)) := by
    symm;apply sum_fiberwise_of_maps_to
    intro n hn
    apply mem_range.mpr;apply Nat.lt_succ_of_le;apply Nat.log_mono_right
    apply (mem_Icc.mp hn).2.trans
    cases b <;> simp [hurwitzOppositeHalf,Nat.div_le_self]
  rw [Fintype.sum_bool,←part false,←part true]
  simp only [hurwitzOppositeHalf,hurwitzOppositeSign,Bool.false_eq_true,ite_false,ite_true,one_mul,neg_one_mul]
  have h1 : p/2+1≤p := by omega
  rw [←sum_Ico_consecutive _ (by omega : 1≤p/2+1) h1]
  have eq : Ico 1 (p/2+1)=Icc 1 (p/2) := by ext;simp only [mem_Ico,mem_Icc,Nat.lt_succ_iff]
  rw [eq,add_comm (∑ x∈Icc 1 (p-(p/2+1)),f (-(x:ZMod p)))];apply congrArg₂ (·+·) rfl
  apply sum_bij (fun n _ => p-n)
  · intro n hn;obtain ⟨lo,hi⟩:=mem_Ico.mp hn;exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro n hn m hm e;obtain ⟨_,x⟩:=mem_Ico.mp hn;obtain ⟨_,y⟩:=mem_Ico.mp hm;omega
  · intro r hr;obtain ⟨lo,hi⟩:=mem_Icc.mp hr;exact ⟨p-r,mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
  · intro n hn;rw [Nat.cast_sub (mem_Ico.mp hn).2.le,ZMod.natCast_self,zero_sub,neg_neg]

theorem hurwitz_opposite_packet_facts {p j n : ℕ} {a : Bool} (hn : n∈hurwitzOppositePacket p a j) :
    n∈Icc 1 (hurwitzOppositePacketCap p j) ∧ hurwitzOppositePacketCap p j≤2*n ∧ 2*n≤p := by
  obtain ⟨h,eq⟩:=mem_filter.mp hn
  obtain ⟨n1,cap⟩:=mem_Icc.mp h
  have half : 2*n≤p := by cases a <;> simp [hurwitzOppositeHalf] at cap <;> omega
  have low := Nat.pow_log_le_self 2 (x:=n) (by omega)
  have high:=Nat.lt_pow_succ_log_self (by decide : 1<2) n
  rw [eq] at low high
  refine ⟨mem_Icc.mpr ⟨n1,le_min (by omega) high.le⟩,(min_le_right ..).trans ?_,half⟩
  rw [pow_succ];omega

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem hurwitz_opposite_interval_sign_envelope {p : ℕ} [NeZero p] (A : ℤ) (L : ℕ) {n j : ℕ} {a : Bool}
    (hn : n∈hurwitzOppositePacket p a j) (b : Bool) :
    ‖intervalFourier p A L (hurwitzOppositeSign b*(n:ZMod p))‖≤
      4*min (L:ℝ) ((p:ℝ)/(hurwitzOppositePacketCap p j:ℝ)) := by
  obtain ⟨nn,cap,half⟩:=hurwitz_opposite_packet_facts hn
  obtain ⟨n1,nu⟩:=mem_Icc.mp nn
  have n0 : 0<(n:ℝ) := Nat.cast_pos.mpr n1
  have ul : 0<(hurwitzOppositePacketCap p j:ℝ) := Nat.cast_pos.mpr (n1.trans nu)
  have plen:=intervalFourier_norm_le_length (q:=p) A L (hurwitzOppositeSign b*(n:ZMod p))
  have low {r : ℕ} (hr : r<p) (nr : n≤r) (nr' : n≤p-r) :
      ‖intervalFourier p A L (r:ZMod p)‖≤4*((p:ℝ)/(hurwitzOppositePacketCap p j:ℝ)) := by
    have est:=intervalFourier_norm_le_reciprocals (q:=p) A L r (n1.trans nr) hr
    have t1 := inv_anti₀ n0 (Nat.cast_le (α:=ℝ).mpr nr)
    have t2 := inv_anti₀ n0 (Nat.cast_le (α:=ℝ).mpr nr')
    have cc : (hurwitzOppositePacketCap p j:ℝ)≤2*(n:ℝ) := by exact_mod_cast cap
    have h : (n:ℝ)⁻¹ ≤ 2/(hurwitzOppositePacketCap p j:ℝ) := by rwa [←one_div,div_le_div_iff₀ n0 ul,one_mul]
    apply est.trans ((mul_le_mul_of_nonneg_left (add_le_add (t1.trans h) (t2.trans h)) (Nat.cast_nonneg p)).trans_eq ?_)
    ring
  have red : ‖intervalFourier p A L (hurwitzOppositeSign b*(n:ZMod p))‖≤4*((p:ℝ)/(hurwitzOppositePacketCap p j:ℝ)) := by
    cases b
    · simpa [hurwitzOppositeSign] using low (r:=n) (by omega) le_rfl (by omega)
    · have e : ((p-n:ℕ):ZMod p)= -(n:ZMod p) := by rw [Nat.cast_sub (by omega : n≤p),ZMod.natCast_self,zero_sub]
      simpa only [hurwitzOppositeSign,ite_true,neg_one_mul,←e] using low (r:=p-n) (by omega) (by omega) (by omega)
  rcases le_total (L:ℝ) ((p:ℝ)/(hurwitzOppositePacketCap p j:ℝ)) with l|g
  · rw [min_eq_left l];linarith [Nat.cast_nonneg (α:=ℝ) L]
  · rwa [min_eq_right g]

theorem hurwitz_opposite_interval_envelope {p : ℕ} [NeZero p] (A : ℤ) (L : ℕ) {n j : ℕ} {a : Bool}
    (hn : n∈hurwitzOppositePacket p a j) :
    ‖intervalFourier p A L (hurwitzOppositeSign a*(n:ZMod p))‖≤
      4*min (L:ℝ) ((p:ℝ)/(hurwitzOppositePacketCap p j:ℝ)) :=
  hurwitz_opposite_interval_sign_envelope A L hn a

end YoungWu
end

-- FkmQuadrilinearWindow
section
open Real Finset Fkm2014Kl
namespace YoungWu

noncomputable def hurwitzFkmWindowCost (P m u H V : ℝ) :=
  4*sqrt m*u*P^2+
    (4*m*sqrt u*(sqrt H*sqrt V)*P+4*m*u*P^2/sqrt P)*P^((1:ℝ)/4)*sqrt (3+2*log P)

theorem hurwitz_four_short_packet {ε : ℝ} (ep : 0<ε) : ∃ C : ℝ,0<C ∧ ∀ (p M U : ℕ) [Fact p.Prime],
    M<p → 0<U → U≤p → ∀ (a : ZMod p),a≠0 → ∀ f g : ℕ→ℂ,
    (∀ k∈Icc 1 M,‖f k‖≤1) → (∀ k∈Icc 1 U,‖g k‖≤1) →
    ∀ (H V : ℝ),0<H → 0<V → ∀ (b c : Bool) (i j : ℕ) (F G : ZMod p→ℂ),
    (∀ n∈hurwitzOppositePacket p b i,‖F (hurwitzOppositeSign b*(n:ZMod p))‖≤4*min H ((p:ℝ)/(hurwitzOppositePacketCap p i:ℝ))) →
    (∀ n∈hurwitzOppositePacket p c j,‖G (hurwitzOppositeSign c*(n:ZMod p))‖≤4*min V ((p:ℝ)/(hurwitzOppositePacketCap p j:ℝ))) →
    ‖∑ m∈Icc 1 M,f m*∑ u∈Icc 1 U,∑ r∈hurwitzOppositePacket p b i,∑ s∈hurwitzOppositePacket p c j,
       (F (hurwitzOppositeSign b*(r:ZMod p))*G (hurwitzOppositeSign c*(s:ZMod p)))*
        (g u*normKl p (a*(m:ZMod p)*(u:ZMod p)*(hurwitzOppositeSign b*(r:ZMod p))*(hurwitzOppositeSign c*(s:ZMod p))))‖≤
      C*(p:ℝ)^ε*hurwitzFkmWindowCost p M U H V := by
  obtain ⟨D,dp,applyf⟩:=hurwitz_four_short_fkm ep
  refine ⟨16*D,by positivity,fun p M U _ mp up upl a an f g hf hg H V hp vp b c i j F G Fbound Gbound=>?_⟩
  let R := hurwitzOppositePacketCap p i
  let S := hurwitzOppositePacketCap p j
  have pp:= (Fact.out : Nat.Prime p).pos
  have p0:=Nat.cast_pos (α:=ℝ).mpr pp
  have rp : 0<R := lt_min pp (pow_pos (by decide) _)
  have sp : 0<S := lt_min pp (pow_pos (by decide) _)
  let X:=min H ((p:ℝ)/R)
  let Y:=min V ((p:ℝ)/S)
  have xp : 0<X := lt_min hp (div_pos p0 (Nat.cast_pos.mpr rp))
  have yp : 0<Y := lt_min vp (div_pos p0 (Nat.cast_pos.mpr sp))
  let I:=hurwitzOppositePacket p b i
  let J:=hurwitzOppositePacket p c j
  let z (b : Bool) (n : ℕ) : ZMod p:=hurwitzOppositeSign b*(n:ZMod p)
  let v (r : ℕ) := if r∈I then F (z b r)/((4*X:ℝ):ℂ) else 0
  let w (s : ℕ) := if s∈J then G (z c s)/((4*Y:ℝ):ℂ) else 0
  have vp' (r:ℕ) (_ : r∈Icc 1 R) : ‖v r‖≤1 := by
    dsimp only [v];split_ifs with h
    · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),div_le_one (by positivity)];exact Fbound r h
    · simp
  have wp' (s:ℕ) (_ : s∈Icc 1 S) : ‖w s‖≤1 := by
    dsimp only [w];split_ifs with h
    · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),div_le_one (by positivity)];exact Gbound s h
    · simp
  let k:=a*hurwitzOppositeSign b*hurwitzOppositeSign c
  have sgn (b : Bool) : hurwitzOppositeSign (p:=p) b≠0 := by cases b <;> simp [hurwitzOppositeSign]
  have kernel (m u r s : ℕ) : normKl p (a*(m:ZMod p)*(u:ZMod p)*(z b r)*(z c s))=
      normKl p (k*(m:ZMod p)*((r*s*u:ℕ):ZMod p)) := by congr 1;dsimp only [k,z];push_cast;ring
  have t:=applyf p M U R S mp upl (min_le_left ..) (min_le_left ..) k (mul_ne_zero (mul_ne_zero an (sgn b)) (sgn c))
    f g v w hf hg vp' wp'
  let C:ℝ:=16*X*Y
  have cp : 0<C := by dsimp only [C];positivity
  let W (m u r s : ℕ) := v r*w s*(g u*normKl p (k*(m:ZMod p)*((r*s*u:ℕ):ZMod p)))
  have good (r) (hr : r∈I) (s) (hs : s∈J) :
      F (z b r)*G (z c s)=(C:ℂ)*(v r*w s) := by
    simp only [v,w,ite_eq_left hr,ite_eq_left hs,C];push_cast
    field_simp [Complex.ofReal_ne_zero.mpr xp.ne',Complex.ofReal_ne_zero.mpr yp.ne'];ring
  have zz (m u) : (∑ r∈I,∑ s∈J,W m u r s)=∑ r∈Icc 1 R,∑ s∈Icc 1 S,W m u r s := by
    apply Eq.trans (sum_congr rfl (fun r _=>sum_subset (fun s hs=>(hurwitz_opposite_packet_facts hs).1) (fun s _ ns=>by change s∉J at ns;simp [W,w,ns])))
    apply sum_subset (fun r hr=>(hurwitz_opposite_packet_facts hr).1)
    intro r _ nr;change r∉I at nr;simp [W,v,nr]
  have row (m u : ℕ) : (∑ r∈I,∑ s∈J,F (z b r)*G (z c s)*(g u*normKl p (a*(m:ZMod p)*(u:ZMod p)*z b r*z c s)))=
       (C:ℂ)*(∑ r∈Icc 1 R,∑ s∈Icc 1 S,W m u r s) := by
    rw [←zz,mul_sum]
    apply sum_congr rfl;intro r hr;rw [mul_sum];apply sum_congr rfl;intro s hs
    rw [kernel,good r hr s hs];dsimp only [W];ring
  change ‖∑ m∈Icc 1 M,f m*∑ u∈Icc 1 U,∑ r∈I,∑ s∈J,
    F (z b r)*G (z c s)*(g u*normKl p (a*(m:ZMod p)*(u:ZMod p)*z b r*z c s))‖≤_
  simp_rw [row,←mul_sum (Icc 1 U),mul_left_comm (f _) (C:ℂ),←mul_sum (Icc 1 M)]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos cp]
  apply (mul_le_mul_of_nonneg_left t cp.le).trans
  have geo := hurwitz_fkm_packet_budget (M:=M) pp up rp sp hp.le vp.le
  dsimp only at geo ⊢
  change (X*Y)*_≤hurwitzFkmWindowCost p M U H V at geo
  dsimp only [C]
  have bnd:=mul_le_mul_of_nonneg_left geo (show 0≤16*D*(p:ℝ)^ε by positivity)
  convert bnd using 1;ring

end YoungWu
end

-- FkmCompleteSpectrum
section
open Real Finset Fkm2014Kl
namespace YoungWu

private theorem four_swap {α β γ δ : Type*} (R : Finset α) (S : Finset β) (M : Finset γ) (U : Finset δ)
    (f : γ→ℂ) (z : γ→δ→α→β→ℂ) :
    (∑ r∈R,∑ s∈S,∑ m∈M,f m*∑ u∈U,z m u r s)=
      ∑ m∈M,f m*∑ u∈U,∑ r∈R,∑ s∈S,z m u r s := by
  simp only [mul_sum]
  simp_rw [sum_comm (s:=S) (t:=M)]
  rw [sum_comm (s:=R) (t:=M)]
  simp_rw [sum_comm (s:=S) (t:=U),sum_comm (s:=R) (t:=U)]

private theorem four_partition {p : ℕ} [NeZero p] (z : ZMod p→ZMod p→ℂ) :
    (∑ r∈Ico 1 p,∑ s∈Ico 1 p,z r s)=
    ∑ a : Bool,∑ i∈range (Nat.log 2 p+1),∑ b : Bool,∑ j∈range (Nat.log 2 p+1),
      ∑ r∈hurwitzOppositePacket p a i,∑ s∈hurwitzOppositePacket p b j,
        z (hurwitzOppositeSign a*(r:ZMod p)) (hurwitzOppositeSign b*(s:ZMod p)) := by
  rw [hurwitz_opposite_packet_sum (fun r=>∑ s∈Ico 1 p,z r s)]
  apply sum_congr rfl;intro a _;apply sum_congr rfl;intro i _
  have inner (r : ℕ) := hurwitz_opposite_packet_sum (p:=p) (z (hurwitzOppositeSign a*(r:ZMod p)))
  simp_rw [inner]
  rw [sum_comm (s:=hurwitzOppositePacket p a i) (t:=univ)]
  apply sum_congr rfl;intro b _;rw [sum_comm (s:=hurwitzOppositePacket p a i) (t:=range _)]

theorem hurwitz_full_fkm_spectrum {ε : ℝ} (ep : 0<ε) : ∃ C : ℝ,0<C ∧ ∀ (p M U : ℕ) [Fact p.Prime],
    M<p → 0<U → U≤p → ∀ (a : ZMod p),a≠0 → ∀ f g : ℕ→ℂ,
    (∀ k∈Icc 1 M,‖f k‖≤1) → (∀ k∈Icc 1 U,‖g k‖≤1) →
    ∀ (H V : ℝ),0<H → 0<V → ∀ (F G : ZMod p→ℂ),
    (∀ (b : Bool) (i n : ℕ),n∈hurwitzOppositePacket p b i →
      ‖F (hurwitzOppositeSign b*(n:ZMod p))‖≤4*min H ((p:ℝ)/(hurwitzOppositePacketCap p i:ℝ))) →
    (∀ (b : Bool) (i n : ℕ),n∈hurwitzOppositePacket p b i →
      ‖G (hurwitzOppositeSign b*(n:ZMod p))‖≤4*min V ((p:ℝ)/(hurwitzOppositePacketCap p i:ℝ))) →
    ‖∑ m∈Icc 1 M,f m*∑ u∈Icc 1 U,∑ r∈Ico 1 p,∑ s∈Ico 1 p,
       (F (r:ZMod p)*G (s:ZMod p))*(g u*normKl p (a*(m:ZMod p)*(u:ZMod p)*(r:ZMod p)*(s:ZMod p)))‖≤
      C*((Nat.log 2 p+1:ℕ):ℝ)^2*(p:ℝ)^ε*hurwitzFkmWindowCost p M U H V := by
  obtain ⟨D,dp,h⟩:=hurwitz_four_short_packet ep
  refine ⟨4*D,by positivity,fun p M U _ mp up ul a an f g hf hg H V hp vp F G hf' hg'=>?_⟩
  let N:=Nat.log 2 p+1
  let I:=range N
  let T:=D*(p:ℝ)^ε*hurwitzFkmWindowCost p M U H V
  let z (m u : ℕ) (r s : ZMod p) := F r*G s*(g u*normKl p (a*(m:ZMod p)*(u:ZMod p)*r*s))
  let K (r s : ZMod p) := ∑ m∈Icc 1 M,f m*∑ u∈Icc 1 U,z m u r s
  have band (b c : Bool) (i j : ℕ) :
      ‖∑ r∈hurwitzOppositePacket p b i,∑ s∈hurwitzOppositePacket p c j,
        K (hurwitzOppositeSign b*(r:ZMod p)) (hurwitzOppositeSign c*(s:ZMod p))‖≤T := by
    dsimp only [K]
    rw [four_swap]
    exact h p M U mp up ul a an f g hf hg H V hp vp b c i j F G (hf' b i) (hg' c j)
  have e:=four_partition (p:=p) K
  change ‖∑ m∈Icc 1 M,f m*∑ u∈Icc 1 U,∑ r∈Ico 1 p,∑ s∈Ico 1 p,z m u r s‖≤_
  rw [←four_swap]
  change ‖∑ r∈Ico 1 p,∑ s∈Ico 1 p,K r s‖≤_
  rw [e]
  calc
    _ ≤ ∑ _b : Bool,∑ _i∈range (Nat.log 2 p+1),∑ _c : Bool,∑ _j∈range (Nat.log 2 p+1),T := by
      apply (norm_sum_le ..).trans;apply sum_le_sum;intro b _
      apply (norm_sum_le ..).trans;apply sum_le_sum;intro i _
      apply (norm_sum_le ..).trans;apply sum_le_sum;intro c _
      apply (norm_sum_le ..).trans;apply sum_le_sum;intro j _
      exact band b c i j
    _ = _ := by
      simp only [sum_const,card_range,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
      dsimp only [T];ring

end YoungWu
end
