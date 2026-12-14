import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part022SignedRayDecay
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers

-- SameVariableBoxes
section
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu

open private masked_sum from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass

private theorem arbitrary_variation :
    ∃ E : ℝ,0≤E ∧ ∀ (p H K k x X : ℕ),1≤p → 0<H → 0<K → K≤k → H≤x → x≤X → X≤2*H → ∀ s : Bool,
    hurwitzWindowVariation x X (fun h => hurwitzMellinSignedRayWeight p ((h,k),s))≤
      E*(1+log p)/sqrt ((H:ℝ)*K) := by
  obtain ⟨E,e0,F⟩ := hurwitz_mellin_signed_window_variation
  refine ⟨E,e0,?_⟩
  intro p H K k x X pp hp kp kk hx xX XH s
  have xp := hp.trans_le hx
  have k0 := kp.trans_le kk
  have p1 : (1:ℝ)≤p := by exact_mod_cast pp
  have HK := mul_pos (Nat.cast_pos (α:=ℝ).mpr hp) (Nat.cast_pos.mpr kp)
  have low : (1:ℝ)≤(x:ℝ)*k := by exact_mod_cast Nat.mul_pos xp k0
  have ln := log_le_log (div_pos (zero_lt_one.trans_le p1) (zero_lt_one.trans_le low)) (div_le_self (zero_le_one.trans p1) low)
  have wk := F pp k0 xp xX (by omega) s
  exact wk.trans (div_le_div₀ (mul_nonneg e0 (by linarith [log_nonneg p1] : 0≤1+log (p:ℝ)))
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (max_le (log_nonneg p1) ln)) e0) (sqrt_pos.mpr HK)
    (sqrt_le_sqrt (by exact_mod_cast Nat.mul_le_mul hx kk)))

noncomputable def hurwitzSameVariableDiscrepancy (p : ℕ) (s t : Bool) (a b x X y Y : ℕ) :=
  ∑ h∈Ioc x X,∑ j∈Ioc y Y,
    (hurwitzMellinSignedRayWeight p ((h,a),s)*conj (hurwitzMellinSignedRayWeight p ((j,b),t)))*
    hurwitzPrimitiveLinearKernel p a b (s.xor t) h j

theorem hurwitz_same_variable_log_budget :
    ∃ D : ℝ,0≤D ∧ ∀ (p : ℕ) [Fact p.Prime] {H J K L : ℕ},0<K → 0<L → 2*K<p → 2*L<p → 2*K≤H → 2*L≤J →
    ∀ (S : Finset (ℕ×ℕ)),S⊆Icc K (2*K) ×ˢ Icc L (2*L) → ∀ (s t : Bool) (x X y Y : ℕ×ℕ→ℕ),
    (∀ z∈S,H≤x z ∧ x z≤X z ∧ X z≤2*H ∧ J≤y z ∧ y z≤Y z ∧ Y z≤2*J) →
    (∑ z∈S,‖hurwitzSameVariableDiscrepancy p s t z.1 z.2 (x z) (X z) (y z) (Y z)‖)≤
    D*(1+log p)^11*hurwitzSameAspectCost p H K J L := by
  obtain ⟨C,c0,A⟩ := hurwitz_weighted_gcd_average
  obtain ⟨E,e0,V⟩ := arbitrary_variation
  refine ⟨16*C*E^2,by positivity,?_⟩
  intro p _ H J K L kp lp kP lP kH lJ S sub s t x X y Y ends
  have pp := (Fact.out : p.Prime).one_le
  have p1 : (1:ℝ)≤p := by exact_mod_cast pp
  have p0 := zero_lt_one.trans_le p1
  have hp : 0<H := by omega
  have jp : 0<J := by omega
  have h0 := Nat.cast_pos (α:=ℝ).mpr hp
  have j0 := Nat.cast_pos (α:=ℝ).mpr jp
  have k0 := Nat.cast_pos (α:=ℝ).mpr kp
  have l0 := Nat.cast_pos (α:=ℝ).mpr lp
  let W := 1+log (p:ℝ)
  have w0 : 0≤W := by dsimp [W];linarith [log_nonneg p1]
  let m := sqrt ((H:ℝ)*K*((J:ℝ)*L))
  have mp : 0 < m := sqrt_pos.mpr (mul_pos (mul_pos h0 k0) (mul_pos j0 l0))
  let U := ((H:ℝ)*L+J*K)/p
  let M := min ((H:ℝ)/K) ((J:ℝ)/L)
  have u0 : 0≤U := by dsimp [U];positivity
  have m0 : 0≤M := le_min (div_nonneg h0.le k0.le) (div_nonneg j0.le l0.le)
  let V1 := E*W/sqrt ((H:ℝ)*K)
  let V2 := E*W/sqrt ((J:ℝ)*L)
  have v1 : 0≤V1 := div_nonneg (mul_nonneg e0 w0) (sqrt_nonneg _)
  have v2 : 0≤V2 := div_nonneg (mul_nonneg e0 w0) (sqrt_nonneg _)
  have props (z : ℕ×ℕ) (hz : z∈S) : (K≤z.1 ∧ z.1≤2*K) ∧ (L≤z.2 ∧ z.2≤2*L) :=
    ⟨mem_Icc.mp (mem_product.mp (sub hz)).1,mem_Icc.mp (mem_product.mp (sub hz)).2⟩
  have incl : S⊆Icc 1 (2*K) ×ˢ Icc 1 (2*L) := by
    intro z hz
    obtain ⟨a,b⟩ := props z hz
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨kp.trans_le a.1,a.2⟩,mem_Icc.mpr ⟨lp.trans_le b.1,b.2⟩⟩
  let wt (z : ℕ×ℕ) := hurwitzTau z.1*hurwitzTau z.2*(Nat.gcd z.1 z.2:ℝ)
  let coef := 4*(1+U+M)*V1*V2
  have coef0 : 0≤coef := by dsimp only [coef];positivity
  have row (z : ℕ×ℕ) (hz : z∈S) :
      ‖hurwitzSameVariableDiscrepancy p s t z.1 z.2 (x z) (X z) (y z) (Y z)‖≤wt z*coef := by
    obtain ⟨a,b⟩ := props z hz
    obtain ⟨hx,xX,XH,jy,yY,YJ⟩ := ends z hz
    have ap := kp.trans_le a.1
    have bp := lp.trans_le b.1
    let g : ℝ := Nat.gcd z.1 z.2
    have g1 : 1≤g := by dsimp only [g];exact_mod_cast (show 1 ≤ Nat.gcd z.1 z.2 from Nat.gcd_pos_of_pos_left z.2 ap)
    have short : ((z.2:ℝ)*H+z.1*J)/p ≤ 2*U := by
      dsimp only [U];rw [←mul_div_assoc]
      apply div_le_div_of_nonneg_right _ p0.le
      have ar : (z.1:ℝ)≤2*K := by exact_mod_cast a.2
      have br : (z.2:ℝ)≤2*L := by exact_mod_cast b.2
      nlinarith only [mul_le_mul_of_nonneg_right br h0.le,mul_le_mul_of_nonneg_right ar j0.le]
    have pair := min_le_min (div_le_div_of_nonneg_left h0.le k0 (by exact_mod_cast a.1 : (K:ℝ)≤z.1))
      (div_le_div_of_nonneg_left j0.le l0 (by exact_mod_cast b.1 : (L:ℝ)≤z.2))
    let B := 2*(z.1.divisors.card:ℝ)*z.2.divisors.card*(1+((z.2:ℝ)*H+z.1*J)/p+
      g*min ((H:ℝ)/z.1) ((J:ℝ)/z.2))
    have B0 : 0≤B := by dsimp only [B,g];positivity [le_min (div_nonneg h0.le (Nat.cast_nonneg (α:=ℝ) z.1)) (div_nonneg j0.le (Nat.cast_nonneg (α:=ℝ) z.2))]
    let f (h : ℕ) := hurwitzMellinSignedRayWeight p ((h,z.1),s)
    let q (j : ℕ) := conj (hurwitzMellinSignedRayWeight p ((j,z.2),t))
    have bound := hurwitz_rectangle_abel (x z) (X z) (y z) (Y z) f q (hurwitzPrimitiveLinearKernel p z.1 z.2 (s.xor t)) B0
      (fun i hi j hj=>by
        rw [masked_sum,Complex.norm_real,Real.norm_eq_abs]
        obtain ⟨a',b'⟩ := mem_Ioc.mp hi
        obtain ⟨c',d'⟩ := mem_Ioc.mp hj
        exact hurwitz_same_primitive_prefix p z.1 z.2 ap (a.2.trans_lt kP) bp (b.2.trans_lt lP) (s.xor t)
          (a.2.trans kH) (b.2.trans lJ) a'.le c'.le (by omega) (by omega))
    have vq : hurwitzWindowVariation (y z) (Y z) q≤V2 := by
      dsimp only [q];rw [hurwitz_window_variation_conj];exact V p J L z.2 _ _ pp jp lp b.1 jy yY YJ t
    have both := (mul_le_mul (mul_le_mul_of_nonneg_left (V p H K z.1 _ _ pp hp kp a.1 hx xX XH s) B0)
      vq (hurwitz_window_variation_nonneg ..) (mul_nonneg B0 v1))
    apply (bound.trans both).trans
    have ur : 1+((z.2:ℝ)*H+z.1*J)/p+g*min ((H:ℝ)/z.1) ((J:ℝ)/z.2)≤ (2*g)*(1+U+M) := by
      have u := le_mul_of_one_le_left u0 g1
      have m' := mul_le_mul_of_nonneg_left pair (zero_le_one.trans g1)
      nlinarith only [short,u,m',mul_nonneg (zero_le_one.trans g1) m0,g1]
    have base := mul_le_mul_of_nonneg_left ur (show 0≤2*(z.1.divisors.card:ℝ)*z.2.divisors.card by positivity)
    dsimp only [coef,wt,B,g] at *
    convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right base v1) v2 using 1;ring
  apply (sum_le_sum row).trans
  rw [←sum_mul]
  have total := A pp kP.le lP.le S incl
  apply (mul_le_mul_of_nonneg_right total coef0).trans_eq
  have shape := hurwitz_aspect_budget_identity h0 k0 j0 l0 p0
  change (((K:ℝ)*L/m)*(1+U+M))=hurwitzSameAspectCost p H K J L at shape
  rw [←shape]
  dsimp only [coef,V1,V2,m,W]
  push_cast
  rw [sqrt_mul (mul_nonneg h0.le k0.le)]
  ring

end YoungWu
end

-- GoodAspect
section
open Real Finset
namespace YoungWu

private theorem pow_ratio {i j : ℕ} (h : j ≤ i) :
    (2:ℝ)^i/2^j=2^(i-j) := by
  nth_rw 1 [←Nat.sub_add_cancel h]
  rw [pow_add,mul_div_cancel_right₀ _ (by positivity)]

private theorem small_ratio {d n : ℕ} (h : 2*n ≤ d) :
    1/(2:ℝ)^d  ≤  (1/(2:ℝ)^n)^2 := by
  rw [div_pow,one_pow,←pow_mul]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

theorem hurwitz_good_aspect_cost {p R : ℝ} (pp : 0<p) {i k j l n : ℕ}
    (ki : k ≤ i) (lj : l ≤ j) (good : ¬HurwitzBadAspect (2*n) (i,k) (j,l))
    (r1 : 1 ≤ R) (rV : R ≤ (2:ℝ)^n)
    (prod : sqrt ((2^i*2^k)*(2^j*2^l))/p ≤ R) :
    hurwitzSameAspectCost p (2^i) (2^k) (2^j) (2^l) ≤ 4*(1/(2:ℝ)^n) := by
  simp only [HurwitzBadAspect,not_or,not_le] at good
  have h1 : 2*n  ≤  i-k := by omega
  have h2 : 2*n  ≤  j-l := by omega
  have h3 : 2*n  ≤  Nat.dist (i-k) (j-l) := by omega
  let V := (2:ℝ)^n
  have vp : 0<V := by dsimp [V];positivity
  have small (a b : ℕ) (ba : b ≤ a) (en : 2*n ≤ a-b) : R*(2^b/(2:ℝ)^a) ≤ 1/V := by
    have eq : (2:ℝ)^b/2^a=1/(2^(a-b):ℝ) := by rw [←pow_ratio ba];field_simp
    rw [eq];apply (mul_le_mul rV (small_ratio en) (by positivity) vp.le).trans_eq
    change V*(1/V)^2=1/V;field_simp
  apply hurwitz_aspect_cost_bound pp (by positivity) (by positivity) (by positivity) (by positivity) r1
    (by positivity) prod (small i k ki h1) (small j l lj h2)
  rw [pow_ratio ki,pow_ratio lj]
  have gap (a b : ℕ) (ab : a ≤ b) (d : 2*n ≤ b-a) :
      (2:ℝ)^a/2^b  ≤  (1/(2:ℝ)^n)^2 := by
    have eq : (2:ℝ)^a/2^b=1/(2^(b-a):ℝ) := by rw [←pow_ratio ab];field_simp
    exact eq.trans_le (small_ratio d)
  by_cases e : i-k ≤ j-l
  · exact (min_le_left ..).trans (gap _ _ e (by dsimp [Nat.dist] at h3;omega))
  · exact (min_le_right ..).trans (gap _ _ (by omega) (by dsimp [Nat.dist] at h3;omega))

noncomputable def hurwitzAngularCutoff (L A : ℝ) : ℕ := ⌈A*log L/log 2⌉₊+1

theorem hurwitz_angular_cutoff {L A : ℝ} (lo : 1 ≤ L) (a0 : 0 ≤ A) :
    L^A ≤ (2:ℝ)^(hurwitzAngularCutoff L A) ∧
    (hurwitzAngularCutoff L A : ℝ)  ≤  (2+A/log 2)*(1+log L) := by
  have lp := zero_lt_one.trans_le lo
  have l2 : 0<log (2:ℝ) := log_pos (by norm_num)
  have n0 := log_nonneg lo
  have nn := div_nonneg (mul_nonneg a0 n0) l2.le
  have c := Nat.le_ceil (A*log L/log 2)
  have u := Nat.ceil_lt_add_one nn
  unfold hurwitzAngularCutoff
  constructor
  · rw [←Real.rpow_natCast]
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (rpow_pos_of_pos lp A)).mp
    rw [Real.logb,log_rpow lp,Nat.cast_add_one]
    linarith
  · rw [Nat.cast_add_one]
    have f := div_nonneg a0 l2.le
    rw [show (2+A/log 2)*(1+log L)=2+2*log L+A/log 2+A*log L/log 2 by ring]
    linarith

end YoungWu
end

-- OrientedLevel
section
open Real Finset
namespace YoungWu

def hurwitzOrientedLevel (z : ℕ×ℕ) : ℕ×ℕ := (Nat.log 2 (z.1-1),Nat.log 2 z.2)

theorem hurwitz_oriented_level {h k : ℕ} (kp : 0<k) (kh : k<h) :
    let (i,j) := hurwitzOrientedLevel (h,k)
    2^i<h ∧ h ≤ 2*2^i ∧ 2^j ≤ k ∧ k<2*2^j ∧ j ≤ i := by
  dsimp only [hurwitzOrientedLevel]
  have hn : h-1≠0 := by omega
  have a := Nat.pow_log_le_self 2 hn
  have b := Nat.lt_pow_succ_log_self (b:=2) (by decide) (h-1)
  have c := Nat.pow_log_le_self 2 kp.ne'
  have d := Nat.lt_pow_succ_log_self (b:=2) (by decide) k
  rw [pow_succ,mul_comm] at b d
  exact ⟨by omega,by omega,c,d,Nat.log_mono_right (by omega)⟩

theorem hurwitz_mem_oriented_level {h k i j : ℕ}
    (l : 2^i<h) (u : h ≤ 2*2^i) (a : 2^j ≤ k) (b : k<2*2^j) :
    hurwitzOrientedLevel (h,k)=(i,j) := by
  apply Prod.ext
  · change Nat.log 2 (h-1)=i
    exact (Nat.log_eq_of_pow_le_of_lt_pow (by change 2^i ≤ h-1;omega) (by rw [pow_succ,mul_comm];omega))
  · change Nat.log 2 k=j
    exact (Nat.log_eq_of_pow_le_of_lt_pow a (by simpa [pow_succ,mul_comm] using b))

def hurwitzLevelArea (a : ℕ×ℕ) : ℕ := 2^(a.1+a.2)

theorem hurwitz_oriented_area {h k : ℕ} (hp : 0<k) (kh : k<h) :
    hurwitzLevelArea (hurwitzOrientedLevel (h,k)) ≤ h*k ∧ h*k ≤ 4*hurwitzLevelArea (hurwitzOrientedLevel (h,k)) := by
  obtain ⟨a,b,c,d,_⟩ := hurwitz_oriented_level hp kh
  dsimp only [hurwitzLevelArea,hurwitzOrientedLevel]
  rw [pow_add]
  exact ⟨Nat.mul_le_mul a.le c,(Nat.mul_le_mul b d.le).trans_eq (by ring)⟩

def hurwitzOrientedShorts (a b : ℕ×ℕ) :=
  Ico (2^a.2) (2*2^a.2) ×ˢ Ico (2^b.2) (2*2^b.2)

noncomputable def hurwitzOrientedPairs (a b : ℕ×ℕ) :=
  hurwitzSameRayPairs (2^a.1) (2^b.1) (hurwitzOrientedShorts a b)

open private joinRay from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass

theorem hurwitz_oriented_pairs_iff {a b : ℕ×ℕ} {z : (ℕ×ℕ)×(ℕ×ℕ)} :
    z∈hurwitzOrientedPairs a b ↔
    (2^a.1<z.1.1 ∧ z.1.1 ≤ 2*2^a.1 ∧ 2^a.2 ≤ z.1.2 ∧ z.1.2<2*2^a.2 ∧ z.1.1.Coprime z.1.2) ∧
    (2^b.1<z.2.1 ∧ z.2.1 ≤ 2*2^b.1 ∧ 2^b.2 ≤ z.2.2 ∧ z.2.2<2*2^b.2 ∧ z.2.1.Coprime z.2.2) := by
  unfold hurwitzOrientedPairs hurwitzSameRayPairs hurwitzOrientedShorts
  constructor
  · rintro hz
    obtain ⟨⟨⟨k,l⟩,⟨h,j⟩⟩,hw,rfl⟩ := mem_image.mp hz
    simp only [mem_filter,mem_product,mem_Ioc,mem_Ico] at hw
    dsimp only [joinRay]
    rcases hw with ⟨⟨⟨⟨c,d⟩,⟨e,f⟩⟩,⟨⟨g,i⟩,⟨m,n⟩⟩⟩,o,q⟩
    exact ⟨⟨g,by omega,c,d,o⟩,⟨m,by omega,e,f,q⟩⟩
  · rintro ⟨⟨a1,a2,a3,a4,a5⟩,b1,b2,b3,b4,b5⟩
    exact mem_image.mpr ⟨((z.1.2,z.2.2),(z.1.1,z.2.1)),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨a3,a4⟩,mem_Ico.mpr ⟨b3,b4⟩⟩,
        mem_product.mpr ⟨mem_Ioc.mpr ⟨a1,by simpa only [two_mul] using a2⟩,mem_Ioc.mpr ⟨b1,by simpa only [two_mul] using b2⟩⟩⟩,a5,b5⟩,rfl⟩

theorem hurwitz_oriented_unit {p h k : ℕ} [Fact p.Prime]
    (hp : 0<h) (hP : h<p) (kp : 0<k) (kP : k<p) (co : h.Coprime k) :
    (h,k)∈hurwitzUnitRays p (p^2) := by
  have unit {x : ℕ} (xp : 0<x) (xP : x<p) : (x:ZMod p)≠0 :=
    fun e=>Nat.not_dvd_of_pos_of_lt xp xP ((ZMod.natCast_eq_zero_iff ..).mp e)
  exact mem_filter.mpr ⟨hurwitz_second_rays_iff.mpr ⟨hp,kp,co,by simpa [sq] using Nat.mul_le_mul hP.le kP.le⟩,
    unit hp hP,unit kp kP⟩

theorem hurwitz_good_axis_laws {p : ℕ} {i k n : ℕ} {T : ℝ} (np : 0<n)
    (small : 2*n<k) (elong : 2*n < i-k) (area : ((2^(i+k):ℕ):ℝ) ≤ p*T)
    (tv : T ≤ (2:ℝ)^n) :
    2*2^k ≤ 2^i ∧ 2*2^i<p := by
  have ki : k+1 ≤ i := by omega
  have ni : n+1<k := by omega
  have first := Nat.pow_le_pow_right (by decide : 0<2) ki
  rw [pow_succ,mul_comm] at first
  have last := pow_lt_pow_right₀ (by norm_num : (1:ℝ)<2) ni
  rw [pow_succ,mul_comm] at last
  have v2 : 2*T<(2:ℝ)^k := (mul_le_mul_of_nonneg_left tv (by norm_num : (0:ℝ) ≤ 2)).trans_lt last
  push_cast at area
  rw [pow_add] at area
  have pos : 0<(2:ℝ)^i := by positivity
  have tp : 0<T := by
    have := (mul_pos pos (by positivity : 0<(2:ℝ)^k)).trans_le area
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg p) h)) this
  have bound : (2*(2:ℝ)^i)*T<(p:ℝ)*T := by
    calc _ = 2^i*(2*T) := by ring
         _ < _ := mul_lt_mul_of_pos_left v2 pos
         _  ≤  _ := area
  exact ⟨first,by exact_mod_cast lt_of_mul_lt_mul_right bound tp.le⟩

end YoungWu
end

-- OrientedGoodCell
section
open Real Finset
namespace YoungWu

private theorem support {p : ℕ} [Fact p.Prime] {a b : ℕ×ℕ}
    (a1 : 2*2^a.1<p) (a2 : 2*2^a.2<p) (b1 : 2*2^b.1<p) (b2 : 2*2^b.2<p) :
    hurwitzOrientedPairs a b⊆hurwitzRayPairs p (p^2) := by
  intro z hz
  obtain ⟨⟨h,h',k,k',c⟩,j,j',l,l',d⟩ := hurwitz_oriented_pairs_iff.mp hz
  exact mem_product.mpr ⟨hurwitz_oriented_unit (Nat.zero_lt_of_lt h) (h'.trans_lt a1)
    ((pow_pos (by decide : 0<2) _).trans_le k) (k'.trans a2) c,
    hurwitz_oriented_unit (Nat.zero_lt_of_lt j) (j'.trans_lt b1)
    ((pow_pos (by decide : 0<2) _).trans_le l) (l'.trans b2) d⟩

theorem hurwitz_oriented_good_cell {A : ℝ} (a0 : 0 ≤ A) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime] (a b : ℕ×ℕ),
    let L := 1+log (p:ℝ)
    let n := hurwitzAngularCutoff L (A+16)
    a.2 ≤ a.1 → b.2 ≤ b.1 →
    (hurwitzLevelArea a:ℝ) ≤ p*L^A → (hurwitzLevelArea b:ℝ) ≤ p*L^A →
    ¬HurwitzBadAspect (2*n) a b → ∀ s t,
    ‖hurwitzSignedPairDiscrepancy p (hurwitzOrientedPairs a b) s t (hurwitzSignedRayWeight p (p^2))‖ ≤ C/L^4 := by
  obtain ⟨D,d0,B⟩ := hurwitz_same_variable_log_budget
  obtain ⟨E,e0,F⟩ := hurwitz_pair_discrepancy_replacement (by norm_num : 0 ≤ (4:ℝ))
  refine ⟨E+4*D,by positivity,?_⟩
  intro p _ a b L n ki lj win win' good s t
  have p1 : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have pp := zero_lt_one.trans_le p1
  have lo : 1 ≤ L := by dsimp [L];linarith [log_nonneg p1]
  have lp := zero_lt_one.trans_le lo
  let R := L^A
  let v := (2:ℝ)^n
  have V := (hurwitz_angular_cutoff lo (show 0 ≤ A+16 by linarith)).1
  change L^(A+16) ≤ v at V
  have r1 : 1 ≤ R := one_le_rpow lo a0
  have rv : R ≤ v := (rpow_le_rpow_of_exponent_le lo (by linarith : A ≤ A+16)).trans V
  have vv : L^15 ≤ v := by
    have q := (rpow_le_rpow_of_exponent_le lo (by linarith : (15:ℝ) ≤ A+16)).trans V
    exact_mod_cast q
  have vp : 0<v := by dsimp [v];positivity
  have np : 0<n := by dsimp [n,hurwitzAngularCutoff];omega
  have ng := good
  simp only [HurwitzBadAspect,not_or,not_le] at ng
  obtain ⟨ak,ap⟩ := hurwitz_good_axis_laws np ng.1 ng.2.2.1 win rv
  obtain ⟨bk,bp⟩ := hurwitz_good_axis_laws np ng.2.1 ng.2.2.2.1 win' rv
  have aa : 2*2^a.2<p := ak.trans_lt (lt_of_le_of_lt (by omega : 2^a.1 ≤ 2*2^a.1) ap)
  have bb : 2*2^b.2<p := bk.trans_lt (lt_of_le_of_lt (by omega : 2^b.1 ≤ 2*2^b.1) bp)
  have w1 : (2:ℝ)^a.1*2^a.2 ≤ (p:ℝ)*R := by simpa only [hurwitzLevelArea,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add] using win
  have w2 : (2:ℝ)^b.1*2^b.2 ≤ (p:ℝ)*R := by simpa only [hurwitzLevelArea,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add] using win'
  have r0 := zero_le_one.trans r1
  have cap := mul_le_mul w1 w2 (by positivity) (mul_nonneg pp.le r0)
  have prod : sqrt (((2:ℝ)^a.1*2^a.2)*(2^b.1*2^b.2))/p ≤ R := by
    apply (div_le_iff₀ pp).mpr
    apply (sqrt_le_left (mul_nonneg r0 pp.le)).mpr
    exact cap.trans_eq (by ring)
  have cost := hurwitz_good_aspect_cost pp ki lj good r1 rv prod
  let S := hurwitzOrientedShorts a b
  have sub : S⊆Icc (2^a.2) (2*2^a.2) ×ˢ Icc (2^b.2) (2*2^b.2) := by
    intro z hz
    obtain ⟨h,k⟩ := mem_product.mp hz
    exact mem_product.mpr ⟨Ico_subset_Icc_self h,Ico_subset_Icc_self k⟩
  have bounds := B p (pow_pos (by decide : 0<2) a.2) (pow_pos (by decide : 0<2) b.2) aa bb ak bk S sub s t
    (fun _=>2^a.1) (fun _=>2*2^a.1) (fun _=>2^b.1) (fun _=>2*2^b.1)
    (fun _ _=>by omega)
  let Y := hurwitzSignedPairDiscrepancy p (hurwitzOrientedPairs a b) s t (hurwitzMellinSignedRayWeight p)
  have yb : ‖Y‖ ≤ D*L^11*(4/v) := by
    dsimp only [Y,hurwitzOrientedPairs]
    rw [hurwitz_same_mellin_fiber p _ _ (by simpa only [two_mul] using ap) (by simpa only [two_mul] using bp)]
    apply (norm_sum_le ..).trans
    have be := bounds.trans (mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_pow,Nat.cast_ofNat,v] using cost :
        hurwitzSameAspectCost p ((2^a.1:ℕ):ℝ) ((2^a.2:ℕ):ℝ) ((2^b.1:ℕ):ℝ) ((2^b.2:ℕ):ℝ) ≤ 4*(1/v)) (mul_nonneg d0 (pow_nonneg lp.le 11)))
    simpa only [hurwitzSameMellinError,hurwitzSameVariableDiscrepancy,two_mul,div_eq_mul_inv,one_mul] using be
  let X := hurwitzSignedPairDiscrepancy p (hurwitzOrientedPairs a b) s t (hurwitzSignedRayWeight p (p^2))
  have rep : ‖X-Y‖ ≤ E*(p:ℝ)^(-(4:ℝ)) := F p _ (support ap aa bp bb) s t
  have head : E*(p:ℝ)^(-(4:ℝ)) ≤ E/L^4 := by
    have le : L ≤ p := by dsimp only [L];linarith [log_le_sub_one_of_pos pp]
    rw [rpow_neg pp.le,rpow_ofNat]
    exact (mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos lp 4) (pow_le_pow_left₀ lp.le le 4)) e0).trans_eq (by ring)
  have tail : D*L^11*(4/v) ≤ (4*D)/L^4 := by
    rw [show D*L^11*(4/v)=4*D*L^11/v by ring,div_le_div_iff₀ vp (pow_pos lp 4)]
    exact (show 4*D*L^11*L^4=4*D*L^15 by ring).trans_le (mul_le_mul_of_nonneg_left vv (by positivity))
  have tri : ‖X‖ ≤ ‖X-Y‖+‖Y‖ := by convert norm_add_le (X-Y) Y using 1;simp
  exact tri.trans ((add_le_add (rep.trans head) (yb.trans tail)).trans_eq (by ring))

end YoungWu
end

-- BadWindowCell
section
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu
open private physical_scale from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part022SignedRayDecay
open private pack_mono from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part022SignedRayDecay
open private difference_flat from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass

noncomputable def hurwitzPairAbsoluteWeight (p : ℕ) [Fact p.Prime] (s t : Bool) (z : (ℕ×ℕ)×(ℕ×ℕ)) : ℝ :=
  ‖hurwitzSignedRayWeight p (p^2) (z.1,s)‖*‖hurwitzSignedRayWeight p (p^2) (z.2,t)‖*
    ((if hurwitzSignedRayResidue p (z.1,s)=hurwitzSignedRayResidue p (z.2,t) then 1 else 0)+(p:ℝ)⁻¹)

def HurwitzWindowRayCell (p : ℕ) [Fact p.Prime] (T : ℝ) (H K : ℕ) (v : ℕ×ℕ) : Prop :=
  v∈hurwitzUnitRays p (p^2) ∧ (p:ℝ)/T≤hurwitzRayArea v ∧ H≤v.1 ∧ v.1≤2*H ∧ K≤v.2 ∧ v.2≤2*K

theorem hurwitz_discrepancy_le_absolute_cell (p : ℕ) [Fact p.Prime] (S : Finset ((ℕ×ℕ)×(ℕ×ℕ))) (s t : Bool) :
    ‖hurwitzSignedPairDiscrepancy p S s t (hurwitzSignedRayWeight p (p^2))‖≤∑ z∈S,hurwitzPairAbsoluteWeight p s t z := by
  rw [difference_flat]
  apply (norm_sum_le ..).trans
  apply sum_le_sum;intro z _
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  by_cases e : hurwitzSignedRayResidue p (z.1,s)=hurwitzSignedRayResidue p (z.2,t)
  · simp only [e,ite_true,one_div]
    exact (abs_sub ..).trans_eq (by rw [abs_one,abs_of_nonneg (by positivity : 0≤(p:ℝ)⁻¹)])
  · simp [e,abs_of_nonneg (by positivity : 0≤(p:ℝ)⁻¹)]

private theorem window_ray_weights :
    ∃ D : ℝ,0≤D ∧ ∀ (p : ℕ) [Fact p.Prime] (T : ℝ),1≤T →
    ∀ {v : ℕ×ℕ},v∈hurwitzUnitRays p (p^2) → (p:ℝ)/T≤hurwitzRayArea v → ∀ s : Bool,
      let M := D*(1+log T)
      let q := hurwitzRayArea v
      ‖hurwitzSignedRayWeight p (p^2) (v,s)‖≤3*M/hurwitzPackingScale p q ∧
      ‖hurwitzSignedRayWeight p (p^2) (v,s)‖≤M*sqrt p/q := by
  obtain ⟨D,dp,row⟩ := hurwitz_signed_ray_sharp_decay (J:=1/2) (by norm_num)
  refine ⟨D,dp,?_⟩
  intro p _ T t1 v mem geo s M q
  obtain ⟨h,k,_,_⟩ := hurwitz_second_ray_facts (mem_filter.mp mem).1
  have qp : 0<q := Nat.cast_pos.mpr (Nat.mul_pos h k)
  have pp := Nat.cast_pos (α:=ℝ).mpr (Fact.out : p.Prime).pos
  have tp := zero_lt_one.trans_le t1
  have m0 : 0≤M := mul_nonneg dp (by linarith [log_nonneg t1])
  have log_ := log_le_log (div_pos pp qp) (show (p:ℝ)/q≤T by
    apply (div_le_iff₀ qp).mpr;rw [mul_comm];exact (div_le_iff₀ tp).mp geo)
  have pref := mul_le_mul_of_nonneg_left (add_le_add (le_rfl (a:=1)) (max_le (log_nonneg t1) log_)) dp
  have r := row p mem s
  change ‖hurwitzSignedRayWeight p (p^2) (v,s)‖≤D*(1+max 0 (log ((p:ℝ)/q)))/sqrt q*min 1 (((p:ℝ)/q)^(1/2:ℝ)) at r
  rw [←sqrt_eq_rpow] at r
  have z := r.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right pref (sqrt_nonneg _)) (le_min zero_le_one (sqrt_nonneg _)))
  refine ⟨z.trans (physical_scale pp qp m0),z.trans ?_⟩
  apply (mul_le_mul_of_nonneg_left (min_le_right 1 (sqrt ((p:ℝ)/q))) (div_nonneg m0 (sqrt_nonneg _))).trans_eq
  rw [sqrt_div pp.le]
  field_simp [(sqrt_pos.mpr qp).ne',qp.ne']
  rw [sq_sqrt qp.le]

theorem hurwitz_bad_window_cell :
    ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime] {T : ℝ},1≤T →
      ∀ {H K J L : ℕ},0<H → 0<K → 0<J → 0<L → ∀ (s t : Bool) (S : Finset ((ℕ×ℕ)×(ℕ×ℕ))),
      (∀ z∈S,HurwitzWindowRayCell p T H K z.1 ∧ HurwitzWindowRayCell p T J L z.2) →
      (∑ z∈S,hurwitzPairAbsoluteWeight p s t z)≤C*(1+log T)^2 := by
  obtain ⟨D,d0,W⟩ := window_ray_weights
  refine ⟨52*D^2,by positivity,?_⟩
  intro p _ T t1 H K J L hp kp jp lp s t S geo
  let M := D*(1+log T)
  let P := S.image Prod.fst
  let Q := S.image Prod.snd
  let X : ℝ := (H:ℝ)*K
  let Y : ℝ := (J:ℝ)*L
  let f (z : (ℕ×ℕ)×(ℕ×ℕ)) := ‖hurwitzSignedRayWeight p (p^2) (z.1,s)‖*‖hurwitzSignedRayWeight p (p^2) (z.2,t)‖
  let col (z : (ℕ×ℕ)×(ℕ×ℕ)) := hurwitzSignedRayResidue p (z.1,s)=hurwitzSignedRayResidue p (z.2,t)
  let U := S.filter col
  have up (z : ℕ×ℕ) (hz : z∈P) : HurwitzWindowRayCell p T H K z := by obtain ⟨z,h,rfl⟩ := mem_image.mp hz;exact (geo z h).1
  have uq (z : ℕ×ℕ) (hz : z∈Q) : HurwitzWindowRayCell p T J L z := by obtain ⟨z,h,rfl⟩ := mem_image.mp hz;exact (geo z h).2
  have m0 : 0≤M := mul_nonneg d0 (by linarith [log_nonneg t1])
  have pp := Nat.cast_pos (α:=ℝ).mpr (Fact.out : p.Prime).pos
  have xp : 0<X := by dsimp [X];positivity
  have yp : 0<Y := by dsimp [Y];positivity
  have bounds {A B : ℕ} (a : 0<A) (b : 0<B) {v : ℕ×ℕ} (hv : HurwitzWindowRayCell p T A B v) (c : Bool) :
      ‖hurwitzSignedRayWeight p (p^2) (v,c)‖≤3*M/hurwitzPackingScale p ((A:ℝ)*B) ∧
      ‖hurwitzSignedRayWeight p (p^2) (v,c)‖≤M*sqrt p/((A:ℝ)*B) := by
    have pos : 0<(A:ℝ)*B := by positivity
    obtain ⟨r,e,h,_,k,_⟩ := hv
    have size : (A:ℝ)*B≤hurwitzRayArea v := by unfold hurwitzRayArea;exact_mod_cast Nat.mul_le_mul h k
    obtain ⟨u,l⟩ := W p T t1 r e c
    have bound := pack_mono (p:=p) pos.le size
    have z : 0<hurwitzPackingScale p ((A:ℝ)*B) := by unfold hurwitzPackingScale;positivity
    exact ⟨u.trans (div_le_div_of_nonneg_left (by positivity) z bound),l.trans (div_le_div_of_nonneg_left (by positivity) pos size)⟩
  let A := hurwitzPackingScale p X
  let B := hurwitzPackingScale p Y
  have ap : 0<A := by dsimp [A,hurwitzPackingScale];positivity
  have bp : 0<B := by dsimp [B,hurwitzPackingScale];positivity
  have count := hurwitz_rectangle_packing_bound hp kp jp lp P Q s t (fun z hz => by
    obtain ⟨r,_,_,h,k,b⟩ := up z hz;exact ⟨r,h,k,b⟩) (fun z hz => by
    obtain ⟨r,_,_,h,k,b⟩ := uq z hz;exact ⟨r,h,k,b⟩) U (fun z hz => by
    obtain ⟨i,e⟩ := mem_filter.mp hz;exact ⟨mem_image_of_mem _ i,mem_image_of_mem _ i,e⟩)
  change (U.card:ℝ)≤4*A*B at count
  have coll : (∑ z∈U,f z)≤36*M^2 := by
    apply (sum_le_sum (g:=fun _=>3*M/A*(3*M/B)) (fun z hz => ?_)).trans
    · rw [sum_const,nsmul_eq_mul]
      apply (mul_le_mul_of_nonneg_right count (by positivity)).trans_eq
      field_simp;ring
    · obtain ⟨u,v⟩ := geo z (mem_filter.mp hz).1
      exact mul_le_mul (bounds hp kp u s).1 (bounds jp lp v t).1 (norm_nonneg _) (by positivity)
  have sub : S⊆(Icc 1 (2*H) ×ˢ Icc 1 (2*K)) ×ˢ (Icc 1 (2*J) ×ˢ Icc 1 (2*L)) := by
    intro z hz;obtain ⟨⟨_,_,h,h',k,k'⟩,⟨_,_,j,j',l,l'⟩⟩ := geo z hz
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hp.trans_le h,h'⟩,mem_Icc.mpr ⟨kp.trans_le k,k'⟩⟩,
      mem_product.mpr ⟨mem_Icc.mpr ⟨jp.trans_le j,j'⟩,mem_Icc.mpr ⟨lp.trans_le l,l'⟩⟩⟩
  have cc := card_le_card sub
  simp only [card_product,Nat.card_Icc,Nat.add_sub_cancel] at cc
  have size : (S.card:ℝ)≤16*X*Y := by
    dsimp only [X,Y]
    exact_mod_cast (cc.trans_eq (by ring))
  have flat : (∑ z∈S,f z)*(p:ℝ)⁻¹≤16*M^2 := by
    have row (z : _) (hz : z∈S) : f z≤(M*sqrt p/X)*(M*sqrt p/Y) :=
      mul_le_mul (bounds hp kp (geo z hz).1 s).2 (bounds jp lp (geo z hz).2 t).2 (norm_nonneg _) (by positivity)
    apply (mul_le_mul_of_nonneg_right (sum_le_sum row) (by positivity : 0≤(p:ℝ)⁻¹)).trans
    rw [sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right size (by positivity)) (by positivity)).trans_eq
    field_simp
    nlinarith only [sq_sqrt pp.le]
  have split : (∑ z∈S,hurwitzPairAbsoluteWeight p s t z)=(∑ z∈U,f z)+(∑ z∈S,f z)*(p:ℝ)⁻¹ := by
    dsimp only [U];rw [sum_mul,sum_filter,←sum_add_distrib]
    apply sum_congr rfl;intro z _
    change f z*((if col z then 1 else 0)+_)=(if col z then f z else 0)+_
    split_ifs <;> ring
  rw [split]
  exact (add_le_add coll flat).trans_eq (by dsimp [M];ring)

end YoungWu
end

-- BadOrientedWindow
section
open Finset Real
open scoped Classical
namespace YoungWu

def HurwitzOrientedWindow (p : ℕ) (T : ℝ) (z : ℕ×ℕ) : Prop :=
  let d := hurwitzLevelArea (hurwitzOrientedLevel z)
  z.2<z.1 ∧ (p:ℝ)/(4*T)≤d ∧ (d:ℝ)≤p*T

private theorem span {p : ℕ} (pp : 0<(p:ℝ)) {T : ℝ} (t1 : 1≤T) :
    ∃ u w : ℕ,(w:ℝ)+1≤(5+2/log 2)*(1+log T) ∧
      ∀ a : ℕ×ℕ,(p:ℝ)/(4*T)≤hurwitzLevelArea a → (hurwitzLevelArea a:ℝ)≤p*T → a.1+a.2∈Icc u (u+w) := by
  let lo := log ((p:ℝ)/(4*T))/log 2
  let u := ⌊max 0 lo⌋₊
  let E := 3+2*log T/log 2
  let w := ⌈E⌉₊
  have tp := zero_lt_one.trans_le t1
  have v := log_nonneg t1
  have l2 := log_pos (by norm_num : 1<(2:ℝ))
  have t2 : 0≤2*log T/log 2 := by positivity
  have ez : 0≤E := by dsimp [E];linarith
  have c := Nat.ceil_lt_add_one ez
  refine ⟨u,w,?_,?_⟩
  · change (⌈E⌉₊:ℝ)+1≤_
    dsimp only [E] at c
    rw [show (5+2/log 2)*(1+log T)=5+5*log T+2/log 2+2*log T/log 2 by ring]
    linarith [div_nonneg (by norm_num : (0:ℝ)≤2) l2.le]
  intro a al au
  let n := a.1+a.2
  have area : (hurwitzLevelArea a:ℝ)=(2:ℝ)^n := by dsimp [hurwitzLevelArea,n];push_cast;rfl
  have ll := log_le_log (div_pos pp (by positivity : 0<4*T)) al
  have uu := log_le_log (by rw [area];positivity) au
  rw [area,log_pow] at ll uu
  have nlo : lo≤n := (div_le_iff₀ l2).mpr ll
  have nl : u≤n := by
    apply (Nat.cast_le (α:=ℝ)).mp
    exact (Nat.floor_le (le_max_left 0 lo)).trans (max_le (Nat.cast_nonneg _) nlo)
  have four : log (4:ℝ)=2*log 2 := by rw [show (4:ℝ)=2^(2:ℕ) by norm_num,log_pow];norm_num
  have frac : ((n:ℝ)-lo)*log 2≤2*log 2+2*log T := by
    dsimp [lo]
    rw [sub_mul,div_mul_cancel₀ _ l2.ne',log_div pp.ne' (by positivity),log_mul (by norm_num) tp.ne',four]
    rw [log_mul pp.ne' tp.ne'] at uu
    linarith only [uu]
  have width := (le_div_iff₀ l2).mpr frac
  have uf := Nat.lt_floor_add_one (max 0 lo)
  have wle := Nat.le_ceil E
  have hi : (n:ℝ)≤(u:ℝ)+(w:ℝ) := by
    dsimp only [u,w,E] at *
    rw [add_div,mul_div_cancel_right₀ _ l2.ne'] at width
    linarith only [le_max_right 0 lo,uf,wle,width]
  exact mem_Icc.mpr ⟨nl,by exact_mod_cast hi⟩

private theorem ray_data {p : ℕ} [Fact p.Prime] {T : ℝ} {x : ℕ×ℕ}
    (mem : x∈hurwitzUnitRays p (p^2)) (win : HurwitzOrientedWindow p T x) :
    let a := hurwitzOrientedLevel x
    HurwitzWindowRayCell p (4*T) (2^a.1) (2^a.2) x ∧ a.2≤a.1 ∧ a.1≤Nat.log 2 (p^2) := by
  obtain ⟨hp,kp,_,cap⟩ := hurwitz_second_ray_facts (mem_filter.mp mem).1
  obtain ⟨less,lo,_⟩ := win
  obtain ⟨l,u,h,k,ji⟩ := hurwitz_oriented_level kp less
  have w := hurwitz_oriented_area kp less
  have cut : (p:ℝ)/(4*T)≤hurwitzRayArea x := lo.trans (by unfold hurwitzRayArea;exact_mod_cast w.1)
  exact ⟨⟨mem,cut,l.le,u,h,k.le⟩,ji,by change Nat.log 2 (x.1-1)≤Nat.log 2 (p^2);exact Nat.log_mono_right ((Nat.sub_le x.1 1).trans ((Nat.le_mul_of_pos_right _ kp).trans cap))⟩

theorem hurwitz_bad_oriented_window {A : ℝ} (a0 : 0≤A) :
    ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime] (S : Finset ((ℕ×ℕ)×(ℕ×ℕ))),
      let L := 1+log (p:ℝ)
      let T := L^A
      S⊆hurwitzRayPairs p (p^2) →
      (∀ z∈S,HurwitzOrientedWindow p T z.1 ∧ HurwitzOrientedWindow p T z.2 ∧
        HurwitzBadAspect (2*hurwitzAngularCutoff L (A+16)) (hurwitzOrientedLevel z.1) (hurwitzOrientedLevel z.2)) →
      ∀ s t : Bool,(∑ z∈S,hurwitzPairAbsoluteWeight p s t z)≤C*L*(1+log L)^5 := by
  obtain ⟨D,d0,B⟩ := hurwitz_bad_window_cell
  let k := 1+2/log 2
  let b := (5+2/log 2)*(1+A)
  let c := 1+2*(2+(A+16)/log 2)
  let d := 1+log 4+A
  have l2 := log_pos (by norm_num : 1<(2:ℝ))
  have l4 := log_nonneg (by norm_num : 1≤(4:ℝ))
  have k0 : 0≤k := by dsimp [k];positivity
  have b0 : 0≤b := by dsimp [b];positivity
  have c0 : 0≤c := by dsimp [c];positivity
  have d0' : 0≤d := by dsimp [d];linarith
  refine ⟨6*D*k*b^2*c*d^2,by positivity,?_⟩
  intro p _ S L T sub win s t
  have p1 := Nat.cast_le (α:=ℝ).mpr (Fact.out : p.Prime).one_le
  have pp := zero_lt_one.trans_le p1
  have pl := log_nonneg p1
  have l1 : 1≤L := by dsimp [L];linarith
  have lp := zero_lt_one.trans_le l1
  let V := 1+log L
  have ll := log_nonneg l1
  have v1 : 1≤V := by dsimp [V];linarith
  have vz := zero_le_one.trans v1
  have t1 : 1≤T := one_le_rpow l1 a0
  have tp := zero_lt_one.trans_le t1
  let W := 2*hurwitzAngularCutoff L (A+16)
  have Wbd : (W:ℝ)+1≤c*V := by
    have z := (hurwitz_angular_cutoff l1 (by linarith : 0≤A+16)).2
    dsimp only [W,c,V];push_cast
    nlinarith only [z,ll]
  obtain ⟨u,w,wb,covers⟩ := span pp t1
  have Tlog : log T=A*log L := log_rpow lp _
  have wbd : (w:ℝ)+1≤b*V := by
    apply wb.trans
    dsimp [b,V];rw [Tlog,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith : 1+A*log L≤(1+A)*(1+log L)) (by positivity)
  have dbd : 1+log (4*T)≤d*V := by
    dsimp [d,V];rw [log_mul (by norm_num) tp.ne',Tlog]
    nlinarith only [ll,a0,mul_nonneg l4 ll]
  let N := Nat.log 2 (p^2)
  have Nbd : (N:ℝ)+1≤k*L := by
    have pow : (2:ℝ)^N≤(p:ℝ)^2 := by exact_mod_cast Nat.pow_log_le_self 2 (pow_ne_zero 2 (Fact.out : p.Prime).ne_zero)
    have q := log_le_log (by positivity) pow
    rw [log_pow,log_pow] at q
    have n := (le_div_iff₀ l2).mpr (by simpa using q : (N:ℝ)*log 2≤2*log p)
    dsimp only [k,L]
    rw [show (1+2/log 2)*(1+log (p:ℝ))=1+2/log 2+log p+2*log p/log 2 by ring]
    linarith [div_nonneg (by norm_num : (0:ℝ)≤2) l2.le]
  let idx (z : (ℕ×ℕ)×(ℕ×ℕ)) := (hurwitzOrientedLevel z.1,hurwitzOrientedLevel z.2)
  let I := S.image idx
  have cnt := hurwitz_bad_aspect_card N u u w W I (by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    obtain ⟨r,q,bad⟩ := win z hz
    obtain ⟨a,b⟩ := mem_product.mp (sub hz)
    have dl := ray_data a r;have dr := ray_data b q
    exact ⟨dl.2.1,dr.2.1,dl.2.2,dr.2.2,covers _ r.2.1 r.2.2,covers _ q.2.1 q.2.2,bad⟩)
  have count : (I.card:ℝ)≤6*((N:ℝ)+1)*(w+1)^2*(W+1) := by exact_mod_cast cnt
  have t4 : 1≤4*T := by linarith
  rw [←sum_fiberwise_of_maps_to (t:=I) (fun z hz=>mem_image_of_mem idx hz) (hurwitzPairAbsoluteWeight p s t)]
  apply (sum_le_sum (g:=fun _ => D*(1+log (4*T))^2) ?_).trans
  · rw [sum_const,nsmul_eq_mul]
    have log0 : 0≤1+log (4*T) := by linarith [log_nonneg t4]
    calc
      _ ≤ (6*((N:ℝ)+1)*(w+1)^2*(W+1))*(D*(1+log (4*T))^2) := mul_le_mul_of_nonneg_right count (by positivity)
      _ ≤ (6*(k*L)*(b*V)^2*(c*V))*(D*(d*V)^2) := by gcongr
      _ = _ := by dsimp only [V];ring
  · intro i _
    apply B p t4 (H:=2^i.1.1) (K:=2^i.1.2) (J:=2^i.2.1) (L:=2^i.2.2) (by positivity) (by positivity) (by positivity) (by positivity)
    intro z hz
    obtain ⟨mem,e⟩ := mem_filter.mp hz
    obtain ⟨r,q,_⟩ := win z mem
    obtain ⟨a,b⟩ := mem_product.mp (sub mem)
    rw [←e]
    exact ⟨(ray_data a r).1,(ray_data b q).1⟩

theorem hurwitz_bad_oriented_window_power {A ε : ℝ} (a0 : 0≤A) (ep : 0<ε) :
    ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime] (S : Finset ((ℕ×ℕ)×(ℕ×ℕ))),
      let L := 1+log (p:ℝ)
      let T := L^A
      S⊆hurwitzRayPairs p (p^2) →
      (∀ z∈S,HurwitzOrientedWindow p T z.1 ∧ HurwitzOrientedWindow p T z.2 ∧
        HurwitzBadAspect (2*hurwitzAngularCutoff L (A+16)) (hurwitzOrientedLevel z.1) (hurwitzOrientedLevel z.2)) →
      ∀ s t : Bool,(∑ z∈S,hurwitzPairAbsoluteWeight p s t z)≤C*L^(1+ε) := by
  obtain ⟨D,d0,M⟩ := hurwitz_bad_oriented_window a0
  let r := ε/5
  have rp : 0<r := by dsimp [r];linarith
  refine ⟨D*(1+1/r)^5,by positivity,?_⟩
  intro p _ S L T sub win s t
  have l1 : 1≤L := by dsimp [L];linarith [log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_le : 1≤(p:ℝ))]
  have lp := zero_lt_one.trans_le l1
  have v0 : 0≤1+log L := by linarith [log_nonneg l1]
  have z : 1+log L≤(1+1/r)*L^r := by
    rw [add_mul,one_mul]
    have q := log_le_rpow_div lp.le rp
    exact add_le_add (one_le_rpow l1 rp.le) (q.trans_eq (by ring))
  apply (M p S sub win s t).trans
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v0 z 5) (mul_nonneg d0 lp.le)).trans_eq
  rw [mul_pow,←rpow_mul_natCast lp.le,show r*(5:ℕ)=ε by dsimp [r];norm_num,rpow_add lp,rpow_one]
  ring

end YoungWu
end

-- OrientedGoodGrid
section
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu


open private difference_flat from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass

noncomputable def hurwitzForwardWindow (p : ℕ) [Fact p.Prime] (T : ℝ) := (hurwitzUnitRays p (p^2)).filter (HurwitzOrientedWindow p T)

def hurwitzOrientedIndex (z : (ℕ×ℕ)×(ℕ×ℕ)) := (hurwitzOrientedLevel z.1,hurwitzOrientedLevel z.2)

private theorem natbound (p : ℕ) [Fact p.Prime] :
    (Nat.log 2 (p^2):ℝ)+1  ≤  (1+2/log 2)*(1+log (p:ℝ)) := by
  have l2 := log_pos (by norm_num : 1<(2:ℝ))
  have lp := log_nonneg (show 1 ≤ (p:ℝ) by exact_mod_cast (Fact.out : p.Prime).one_le)
  have pw : (2:ℝ)^(Nat.log 2 (p^2)) ≤ (p:ℝ)^2 := by exact_mod_cast Nat.pow_log_le_self 2 (pow_ne_zero 2 (Fact.out : p.Prime).ne_zero)
  have lb := log_le_log (by positivity) pw
  rw [log_pow,log_pow] at lb
  have nn : (Nat.log 2 (p^2):ℝ) ≤ 2*log p/log 2 := (le_div_iff₀ l2).mpr (by simpa using lb)
  rw [show (1+2/log 2)*(1+log (p:ℝ))=1+2/log 2+log p+(2*log p/log 2) by ring]
  linarith only [nn,lp,div_nonneg (show (0:ℝ) ≤ 2 by norm_num) l2.le]

theorem hurwitz_discrepancy_fibers {ι : Type*} [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (S : Finset ((ℕ×ℕ)×(ℕ×ℕ))) (I : Finset ι) (idx : (ℕ×ℕ)×(ℕ×ℕ)→ι) (hit : ∀ z∈S,idx z∈I)
    (s t : Bool) (W : (ℕ×ℕ)×Bool→ℂ) :
    hurwitzSignedPairDiscrepancy p S s t W=∑ i∈I,hurwitzSignedPairDiscrepancy p (S.filter fun z=>idx z=i) s t W := by
  simp_rw [difference_flat]
  exact (sum_fiberwise_of_maps_to hit _).symm

private theorem complete_fiber {p : ℕ} [Fact p.Prime] {R : ℝ} {n : ℕ} (np : 0<n) (tv : R ≤ (2:ℝ)^n)
    {a b : ℕ×ℕ} {u v : ℕ×ℕ} (hu : u∈hurwitzForwardWindow p R) (hv : v∈hurwitzForwardWindow p R)
    (au : hurwitzOrientedLevel u=a) (bv : hurwitzOrientedLevel v=b) (good : ¬HurwitzBadAspect (2*n) a b) :
    let G := hurwitzForwardWindow p R
    ((G×ˢG).filter (fun z=>¬HurwitzBadAspect (2*n) (hurwitzOrientedLevel z.1) (hurwitzOrientedLevel z.2))).filter
      (fun z=>hurwitzOrientedIndex z=(a,b))=hurwitzOrientedPairs a b := by
  intro G
  obtain ⟨_,wu⟩ := mem_filter.mp hu
  obtain ⟨_,wv⟩ := mem_filter.mp hv
  obtain ⟨_,alo,ahi⟩ := wu
  obtain ⟨_,blo,bhi⟩ := wv
  rw [au] at alo ahi;rw [bv] at blo bhi
  have ng := good
  simp only [HurwitzBadAspect,not_or,not_le] at ng
  obtain ⟨ak,ap⟩ := hurwitz_good_axis_laws np ng.1 ng.2.2.1 ahi tv
  obtain ⟨bk,bp⟩ := hurwitz_good_axis_laws np ng.2.1 ng.2.2.2.1 bhi tv
  have su := support ap (ak.trans_lt (lt_of_le_of_lt (by omega : 2^a.1 ≤ 2*2^a.1) ap))
    bp (bk.trans_lt (lt_of_le_of_lt (by omega : 2^b.1 ≤ 2*2^b.1) bp))
  ext z
  constructor
  · intro h
    obtain ⟨hh,eq⟩ := mem_filter.mp h
    obtain ⟨x,y⟩ := mem_product.mp (mem_filter.mp hh).1
    have one {r c : ℕ×ℕ} (m : r∈G) (e : hurwitzOrientedLevel r=c) :
        2^c.1<r.1 ∧ r.1 ≤ 2*2^c.1 ∧ 2^c.2 ≤ r.2 ∧ r.2<2*2^c.2 ∧ r.1.Coprime r.2 := by
      obtain ⟨mem,w⟩ := mem_filter.mp m
      obtain ⟨_,kp,co,_⟩ := hurwitz_second_ray_facts (mem_filter.mp mem).1
      have bounds := hurwitz_oriented_level kp w.1
      obtain ⟨a1,a2,a3,a4,_⟩ := bounds
      rw [←e];exact ⟨a1,a2,a3,a4,co⟩
    exact hurwitz_oriented_pairs_iff.mpr ⟨one x (congrArg Prod.fst eq),one y (congrArg Prod.snd eq)⟩
  · intro h
    obtain ⟨⟨a1,a2,a3,a4,_⟩,b1,b2,b3,b4,_⟩ := hurwitz_oriented_pairs_iff.mp h
    have x := hurwitz_mem_oriented_level a1 a2 a3 a4
    have y := hurwitz_mem_oriented_level b1 b2 b3 b4
    have xa : hurwitzOrientedLevel z.1=a := x
    have yb : hurwitzOrientedLevel z.2=b := y
    obtain ⟨uz,vz⟩ := mem_product.mp (su h)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_filter.mpr ⟨uz,by exact ⟨by omega,xa.symm ▸ alo,xa.symm ▸ ahi⟩⟩,
       mem_filter.mpr ⟨vz,by exact ⟨by omega,yb.symm ▸ blo,yb.symm ▸ bhi⟩⟩⟩,
      by simpa only [xa,yb] using good⟩,Prod.ext xa yb⟩

theorem hurwitz_good_oriented_window {A : ℝ} (a0 : 0 ≤ A) :
    ∃ D : ℝ,0 ≤ D ∧ ∀ (p : ℕ) [Fact p.Prime],
    let L := 1+log (p:ℝ)
    let G := hurwitzForwardWindow p (L^A)
    let n := hurwitzAngularCutoff L (A+16)
    ∀ s t,‖hurwitzSignedPairDiscrepancy p ((G×ˢG).filter fun z=>¬HurwitzBadAspect (2*n) (hurwitzOrientedLevel z.1) (hurwitzOrientedLevel z.2))
      s t (hurwitzSignedRayWeight p (p^2))‖ ≤ D := by
  obtain ⟨C,c0,B⟩ := hurwitz_oriented_good_cell a0
  let k : ℝ := 1+2/log 2
  have l2 := log_pos (by norm_num : 1<(2:ℝ))
  have k0 : 0 ≤ k := by dsimp [k];positivity
  refine ⟨k^4*C,by positivity,?_⟩
  intro p _ L G n s t
  let good (z : (ℕ×ℕ)×(ℕ×ℕ)) := ¬HurwitzBadAspect (2*n) (hurwitzOrientedLevel z.1) (hurwitzOrientedLevel z.2)
  let S := (G×ˢG).filter good
  let I := S.image hurwitzOrientedIndex
  let N := Nat.log 2 (p^2)+1
  let J := range N ×ˢ range N
  have l1 : 1 ≤ L := by dsimp [L];linarith [log_nonneg (show 1 ≤ (p:ℝ) by exact_mod_cast (Fact.out : p.Prime).one_le)]
  have lp := zero_lt_one.trans_le l1
  have np : 0<n := Nat.succ_pos _
  have V := (hurwitz_angular_cutoff l1 (show 0 ≤ A+16 by linarith)).1
  have tv : L^A ≤ (2:ℝ)^n := (rpow_le_rpow_of_exponent_le l1 (by linarith : A ≤ A+16)).trans V
  have data {r : ℕ×ℕ} (mem : r∈G) := ray_data (mem_filter.mp mem).1 (mem_filter.mp mem).2
  have incl : I⊆J×ˢJ := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    obtain ⟨h,j⟩ := mem_product.mp (mem_filter.mp hz).1
    have one {r : ℕ×ℕ} (mem : r∈G) : hurwitzOrientedLevel r∈J := by
      obtain ⟨_,d,e⟩ := data mem
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le e),mem_range.mpr (Nat.lt_succ_of_le (d.trans e))⟩
    exact mem_product.mpr ⟨one h,one j⟩
  have cardNat : I.card ≤ N^4 := (card_le_card incl).trans_eq (by simp only [J,card_product,card_range];ring)
  have ct : (I.card:ℝ) ≤ (k*L)^4 := (show (I.card:ℝ) ≤ (N:ℝ)^4 by exact_mod_cast cardNat).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg N) (by simpa only [N,Nat.cast_add_one,k,L] using natbound p) 4)
  let W := hurwitzSignedRayWeight p (p^2)
  have each (i : (ℕ×ℕ)×(ℕ×ℕ)) (hi : i∈I) :
      ‖hurwitzSignedPairDiscrepancy p (S.filter fun z=>hurwitzOrientedIndex z=i) s t W‖ ≤ C/L^4 := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    obtain ⟨m,g⟩ := mem_filter.mp hz
    obtain ⟨u,v⟩ := mem_product.mp m
    have e : (S.filter fun w=>hurwitzOrientedIndex w=hurwitzOrientedIndex z)=hurwitzOrientedPairs (hurwitzOrientedLevel z.1) (hurwitzOrientedLevel z.2) := complete_fiber np tv u v rfl rfl g
    rw [e]
    exact B p _ _ (data u).2.1 (data v).2.1 (mem_filter.mp u).2.2.2 (mem_filter.mp v).2.2.2 g s t
  change ‖hurwitzSignedPairDiscrepancy p S s t W‖ ≤ _
  rw [hurwitz_discrepancy_fibers p S I _ (fun z hz=>mem_image_of_mem _ hz)]
  apply (norm_sum_le ..).trans ((sum_le_sum each).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right ct (div_nonneg c0 (pow_nonneg lp.le 4))).trans_eq (by field_simp [lp.ne'])

end YoungWu
end

-- IndependentOutside
section
open Finset Real
namespace YoungWu
open private geometric_mean from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass

private theorem area_harmonic (p : ℕ) [Fact p.Prime] :
    (∑ v∈hurwitzUnitRays p (p^2),(hurwitzRayArea v)⁻¹)≤4*(1+log p)^2 := by
  let S := hurwitzUnitRays p (p^2)
  have sub : S⊆hurwitzProductRegion (p^2) (p^2) := by
    intro v hv
    obtain ⟨h,k,c,q⟩ := hurwitz_second_ray_facts (mem_filter.mp hv).1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨h,(Nat.le_mul_of_pos_right _ k).trans q⟩,
      mem_Icc.mpr ⟨k,(Nat.le_mul_of_pos_left _ h).trans q⟩⟩,c,q⟩
  have bound := hurwitz_product_harmonic sub
  change (∑ v∈S,(hurwitzRayArea v)⁻¹)≤_
  simp only [hurwitzRayArea,Nat.cast_mul]
  rw [Nat.cast_pow,log_pow] at bound
  have log0 := log_nonneg (show (1:ℝ)≤p by exact_mod_cast (Fact.out : p.Prime).one_le)
  apply bound.trans
  push_cast
  nlinarith

theorem hurwitz_signed_ray_sqrt_l1 : ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime] (s : Bool),
    (∑ v∈hurwitzUnitRays p (p^2),‖hurwitzSignedRayWeight p (p^2) (v,s)‖)≤C*sqrt p*(1+log p)^3 := by
  obtain ⟨C,cp,U⟩ := hurwitz_signed_ray_decay_strong
  refine ⟨4*C,by positivity,fun p _ s => ?_⟩
  let S := hurwitzUnitRays p (p^2)
  let L := 1+log (p:ℝ)
  have pp := Nat.cast_pos (α:=ℝ).mpr (Fact.out : p.Prime).pos
  have lp : 0≤L := by dsimp [L];linarith [log_nonneg (show (1:ℝ)≤p by exact_mod_cast (Fact.out : p.Prime).one_le)]
  have row (v) (hv : v∈S) : ‖hurwitzSignedRayWeight p (p^2) (v,s)‖≤(C*L*sqrt p)*(hurwitzRayArea v)⁻¹ := by
    let q := hurwitzRayArea v
    obtain ⟨k,h,_,_⟩ := hurwitz_second_ray_facts (mem_filter.mp hv).1
    have qp : 0<q := Nat.cast_pos.mpr (Nat.mul_pos k h)
    have t := geometric_mean pp qp
    have root : sqrt (q/(p:ℝ))*sqrt p/q=(sqrt q)⁻¹ := by
      rw [sqrt_div qp.le,div_mul_cancel₀ _ (sqrt_pos.mpr pp).ne',div_eq_iff qp.ne']
      field_simp [(sqrt_pos.mpr qp).ne'];nlinarith only [sq_sqrt qp.le]
    apply (U p hv s).trans
    change C*L/sqrt q*min 1 (p/q)≤(C*L*sqrt p)*q⁻¹
    rw [div_eq_mul_inv,←root]
    calc
      _=(C*L*sqrt p*q⁻¹)*(sqrt (q/p)*min 1 (p/q)) := by ring
      _≤_ := mul_le_of_le_one_right (by positivity) t
  apply (sum_le_sum row).trans
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left (area_harmonic p) (by positivity : 0≤C*L*sqrt p)).trans_eq (by dsimp [L];ring)

noncomputable def hurwitzIndependentAbsoluteMass (p : ℕ) (S : Finset ((ℕ×ℕ)×(ℕ×ℕ))) (s t : Bool) : ℝ :=
  (∑ z∈S,‖hurwitzSignedRayWeight p (p^2) (z.1,s)‖*‖hurwitzSignedRayWeight p (p^2) (z.2,t)‖)/(p-1:ℕ)

theorem hurwitz_independent_outside :
    ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime] {T : ℝ},1≤T → ∀ (S : Finset ((ℕ×ℕ)×(ℕ×ℕ))),
    S⊆hurwitzRayPairs p (p^2) →
    (∀ z∈S,hurwitzOutsideWindow p T (hurwitzRayArea z.1) ∨ hurwitzOutsideWindow p T (hurwitzRayArea z.2)) →
    ∀ s t : Bool,hurwitzIndependentAbsoluteMass p S s t≤C*(1+log p)^6/T := by
  obtain ⟨D,dp,Z⟩ := hurwitz_outside_pair_weight
  refine ⟨32*D,by positivity,fun p _ {T} t1 S sub ext s t => ?_⟩
  let L := 1+log (p:ℝ)
  let R := hurwitzUnitRays p (p^2)
  let a (v : ℕ×ℕ) := (hurwitzRayArea v)⁻¹
  have pp := (Fact.out : p.Prime).two_le
  have p0 : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have tp := zero_lt_one.trans_le t1
  have lp : 0≤L := by dsimp [L];linarith [log_nonneg (show (1:ℝ)≤p by exact_mod_cast (Fact.out : p.Prime).one_le)]
  have pos {v : ℕ×ℕ} (v0 : v∈R) : 0<hurwitzRayArea v := by
    obtain ⟨a,b,_,_⟩ := hurwitz_second_ray_facts (mem_filter.mp v0).1
    exact Nat.cast_pos.mpr (Nat.mul_pos a b)
  have row (z) (hz : z∈S) : ‖hurwitzSignedRayWeight p (p^2) (z.1,s)‖*‖hurwitzSignedRayWeight p (p^2) (z.2,t)‖≤
      (D*L^2/T*p)*(a z.1*a z.2) := by
    obtain ⟨v,w⟩ := mem_product.mp (sub hz)
    exact (Z p (sub hz) s t (pos v) (pos w) t1 le_rfl (ext z hz)).trans_eq (by dsimp only [L,a];ring)
  have total : (∑ z∈S,a z.1*a z.2)≤(4*L^2)^2 := by
    have a0 (v : ℕ×ℕ) : 0≤a v := inv_nonneg.mpr (Nat.cast_nonneg _)
    apply (sum_le_sum_of_subset_of_nonneg sub fun z _ _ => mul_nonneg (a0 z.1) (a0 z.2)).trans
    change (∑ z∈R×ˢR,a z.1*a z.2)≤_
    rw [sum_product,←sum_mul_sum,←sq]
    exact pow_le_pow_left₀ (sum_nonneg fun v _ => a0 v) (area_harmonic p) 2
  have num := sum_le_sum row
  rw [←mul_sum] at num
  have b := num.trans (mul_le_mul_of_nonneg_left total (by positivity))
  have dd : (0:ℝ)<(p-1:ℕ) := by exact_mod_cast (show 0<p-1 by omega)
  apply (div_le_iff₀ dd).mpr
  apply b.trans
  have lim : (p:ℝ)≤2*(p-1:ℕ) := by exact_mod_cast (show p≤2*(p-1) by omega)
  calc
    _ = (16*D*L^6/T)*p := by ring
    _ ≤ (16*D*L^6/T)*(2*(p-1:ℕ)) := mul_le_mul_of_nonneg_left lim (by positivity)
    _ = _ := by dsimp only [L];ring

end YoungWu
end

-- OrientationMass
section
open Finset
open scoped ComplexConjugate Classical
namespace YoungWu

noncomputable def hurwitzRaySignTotal (p N : ℕ) (v : ℕ×ℕ) : ℂ := ∑ s : Bool,hurwitzSignedRayWeight p N (v,s)

noncomputable def hurwitzIndependentMass (p N : ℕ) (T : Finset ((ℕ×ℕ)×(ℕ×ℕ))) : ℝ :=
  (∑ z∈T,hurwitzRaySignTotal p N z.1*conj (hurwitzRaySignTotal p N z.2)).re/(p-1:ℕ)

theorem hurwitz_independent_mass_signs (p N : ℕ) (T : Finset ((ℕ×ℕ)×(ℕ×ℕ))) :
    hurwitzIndependentMass p N T=(∑ s : Bool,∑ t : Bool,∑ z∈T,hurwitzSignedRayWeight p N (z.1,s)*
      conj (hurwitzSignedRayWeight p N (z.2,t))).re/(p-1:ℕ) := by
  unfold hurwitzIndependentMass hurwitzRaySignTotal
  simp only [map_sum,sum_mul_sum]
  congr 2
  rw [sum_comm]
  apply sum_congr rfl;intro s _;rw [sum_comm]

private theorem swap_unit {p N : ℕ} {v : ℕ×ℕ} (mem : v∈hurwitzUnitRays p N) : v.swap∈hurwitzUnitRays p N := by
  obtain ⟨ray,h,k⟩ := mem_filter.mp mem
  obtain ⟨hp,kp,c,l⟩ := hurwitz_second_rays_iff.mp ray
  exact mem_filter.mpr ⟨hurwitz_second_rays_iff.mpr ⟨kp,hp,c.symm,(Nat.mul_comm ..).le.trans l⟩,k,h⟩

theorem hurwitz_signed_weight_swap {p N : ℕ} {v : ℕ×ℕ} (mem : v∈hurwitzUnitRays p N) (s : Bool) :
    hurwitzSignedRayWeight p N (v.swap,s)=hurwitzSignedRayWeight p N (v,s) := by
  have vr := (mem_filter.mp mem).1
  have sv := (mem_filter.mp (swap_unit mem)).1
  have gc : hurwitzSecondGcds N v.swap=hurwitzSecondGcds N v := by
    ext d
    rw [hurwitz_second_gcds_iff sv,hurwitz_second_gcds_iff vr]
    simp only [Prod.fst_swap,Prod.snd_swap,mul_right_comm (d^2) v.2 v.1]
  have eq (κ) : hurwitzSecondRadialWeight p N v.swap κ=hurwitzSecondRadialWeight p N v κ := by
    simp only [hurwitzSecondRadialWeight,gc,Prod.fst_swap,Prod.snd_swap,mul_comm (v.2:ℝ) v.1,mul_right_comm _ v.2 v.1]
  cases s <;> simp [hurwitzSignedRayWeight,eq]

end YoungWu
end

-- ForwardWindowVariance
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu
open private difference_flat from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass

theorem hurwitz_discrepancy_partition (p : ℕ) [Fact p.Prime] (S : Finset ((ℕ×ℕ)×(ℕ×ℕ)))
    (P : (ℕ×ℕ)×(ℕ×ℕ)→Prop) (s t : Bool) (W : (ℕ×ℕ)×Bool→ℂ) :
    hurwitzSignedPairDiscrepancy p S s t W=hurwitzSignedPairDiscrepancy p (S.filter P) s t W+
      hurwitzSignedPairDiscrepancy p (S.filter fun z=>¬P z) s t W := by
  simp only [difference_flat]
  exact (sum_filter_add_sum_filter_not ..).symm

theorem hurwitz_forward_window_variance {A ε : ℝ} (a0 : 0 ≤ A) (ep : 0<ε) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime],
    let L := 1+log (p:ℝ)
    let G := hurwitzForwardWindow p (L^A)
    ∀ s t,‖hurwitzSignedPairDiscrepancy p (G×ˢG) s t (hurwitzSignedRayWeight p (p^2))‖ ≤ C*L^(1+ε) := by
  obtain ⟨B,b0,Bd⟩ := hurwitz_bad_oriented_window_power a0 ep
  obtain ⟨D,d0,Gd⟩ := hurwitz_good_oriented_window a0
  refine ⟨B+D,add_nonneg b0 d0,?_⟩
  intro p _ L G s t
  let P (z : (ℕ×ℕ)×(ℕ×ℕ)) := HurwitzBadAspect (2*hurwitzAngularCutoff L (A+16)) (hurwitzOrientedLevel z.1) (hurwitzOrientedLevel z.2)
  let S := (G×ˢG).filter P
  have scope {z : (ℕ×ℕ)×(ℕ×ℕ)} (h : z∈S) := mem_product.mp (mem_filter.mp h).1
  have sub : S⊆hurwitzRayPairs p (p^2) := fun _ hz=>mem_product.mpr ⟨(mem_filter.mp (scope hz).1).1,(mem_filter.mp (scope hz).2).1⟩
  have bad := Bd p S sub (fun z hz=>⟨(mem_filter.mp (scope hz).1).2,(mem_filter.mp (scope hz).2).2,(mem_filter.mp hz).2⟩) s t
  have s1 : 1 ≤ L^(1+ε) := one_le_rpow (by dsimp [L];linarith [log_nonneg (show 1 ≤ (p:ℝ) by exact_mod_cast (Fact.out : p.Prime).one_le)]) (by linarith)
  rw [hurwitz_discrepancy_partition p (G×ˢG) P,add_mul]
  exact (norm_add_le ..).trans (add_le_add ((hurwitz_discrepancy_le_absolute_cell p S s t).trans bad)
    ((Gd p s t).trans (le_mul_of_one_le_right d0 s1)))

noncomputable def hurwitzSymmetricWindow (p : ℕ) [Fact p.Prime] (T : ℝ) :=
  let G := hurwitzForwardWindow p T
  G ∪ G.image Prod.swap

theorem hurwitz_forward_window_diagonal {A ε : ℝ} (a0 : 0 ≤ A) (ep : 0<ε) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime],
    let L := 1+log (p:ℝ)
    let U := hurwitzSymmetricWindow p (L^A)
    ∀ s : Bool,(∑ v∈U,‖hurwitzSignedRayWeight p (p^2) (v,s)‖^2) ≤ C*L^(1+ε) := by
  obtain ⟨C,c0,H⟩ := hurwitz_bad_oriented_window_power a0 ep
  refine ⟨2*C,by positivity,?_⟩
  intro p _ L U s
  let G := hurwitzForwardWindow p (L^A)
  let diag (v : ℕ×ℕ) := (v,v)
  let S := G.image diag
  let W (v : ℕ×ℕ) := ‖hurwitzSignedRayWeight p (p^2) (v,s)‖^2
  have inj : Function.Injective diag := fun _ _ e=>congrArg Prod.fst e
  have sub : S⊆hurwitzRayPairs p (p^2) := by
    intro z hz;obtain ⟨v,h,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).1⟩
  have h := H p S sub (fun z hz=>by
    obtain ⟨v,h,rfl⟩ := mem_image.mp hz
    exact ⟨(mem_filter.mp h).2,(mem_filter.mp h).2,Or.inr (Or.inr (Or.inr (Or.inr (by simp [diag,Nat.dist]))))⟩) s s
  have diagbound : (∑ v∈G,W v) ≤ C*L^(1+ε) := by
    apply le_trans _ h
    rw [show S=G.image diag from rfl,sum_image inj.injOn]
    apply sum_le_sum;intro v _
    unfold W hurwitzPairAbsoluteWeight
    dsimp only [diag]
    simp only [ite_true,eq_self,←sq]
    exact le_mul_of_one_le_right (sq_nonneg _) (by linarith [inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) p)])
  have same : (∑ v∈G.image Prod.swap,W v)=∑ v∈G,W v := by
    rw [sum_image Prod.swap_injective.injOn]
    exact sum_congr rfl (fun v hv=>by dsimp only [W];rw [hurwitz_signed_weight_swap (mem_filter.mp hv).1])
  have dis : Disjoint G (G.image Prod.swap) := by
    apply disjoint_left.mpr
    intro v h m
    obtain ⟨w,hw,rfl⟩ := mem_image.mp m
    have f : w.2<w.1 := (mem_filter.mp hw).2.1
    have g : w.1<w.2 := (mem_filter.mp h).2.1
    omega
  change (∑ v∈G ∪ G.image Prod.swap,W v) ≤ _
  rw [sum_union dis,same]
  linarith only [diagbound]

end YoungWu
end

-- DirectionalEnergy
section
open Finset
open scoped Classical ComplexConjugate
namespace YoungWu

private noncomputable def delta {p : ℕ} (x a : ZMod p) : ℂ := if a=x then 1 else 0

noncomputable def hurwitzResidueKernel (p : ℕ) (x a : ZMod p) : ℂ := delta x a-(p:ℂ)⁻¹

noncomputable def hurwitzCenteredRayProfile (p : ℕ) [Fact p.Prime] (G : Finset (ℕ×ℕ))
    (s : Bool) (W : HurwitzSignedRay→ℂ) (a : ZMod p) : ℂ :=
  ∑ v∈G,W (v,s)*hurwitzResidueKernel p (hurwitzSignedRayResidue p (v,s)) a

private theorem delta_eval {p : ℕ} [Fact p.Prime] (x : ZMod p) (f : ZMod p→ℂ) :
    (∑a : ZMod p,delta x a*f a)=f x := by simp [delta,ite_mul]

private theorem kernel_cov (p : ℕ) [Fact p.Prime] (x y : ZMod p) :
    (∑ a : ZMod p,hurwitzResidueKernel p x a*conj (hurwitzResidueKernel p y a))=
    (if x=y then (1:ℂ) else 0)-(p:ℂ)⁻¹ := by
  let k := (p:ℂ)⁻¹
  have con (z a : ZMod p) : conj (delta z a)=delta z a := by by_cases e : a=z <;> simp [delta,e]
  have ck : conj k=k := by simp [k]
  have sumd (z : ZMod p) : (∑ a : ZMod p,delta z a)=1 := by simp [delta]
  have main : (∑ a : ZMod p,delta x a*delta y a)=delta y x := delta_eval ..
  change (∑ a : ZMod p,(delta x a-k)*conj (delta y a-k))=_
  simp only [map_sub,con,ck,sub_mul,mul_sub,sum_sub_distrib,main,←sum_mul,←mul_sum,sumd,one_mul,mul_one]
  have p0 : (p:ℂ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  dsimp [k,delta]
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  field_simp
  ring

theorem hurwitz_rectangle_covariance (p : ℕ) [Fact p.Prime] (G H : Finset (ℕ×ℕ)) (s t : Bool)
    (W : HurwitzSignedRay→ℂ) :
    hurwitzSignedPairDiscrepancy p (G×ˢH) s t W=
    ∑ a : ZMod p,hurwitzCenteredRayProfile p G s W a*conj (hurwitzCenteredRayProfile p H t W a) := by
  let R (v : ℕ×ℕ) (b : Bool) := hurwitzSignedRayResidue p (v,b)
  let K := hurwitzResidueKernel p
  let F (v u : ℕ×ℕ) := W (v,s)*conj (W (u,t))
  have pair (v u : ℕ×ℕ) : (∑ a : ZMod p,W (v,s)*K (R v s) a*conj (W (u,t)*K (R u t) a))=
      (if R v s=R u t then F v u else 0)-(p:ℂ)⁻¹*F v u := by
    have e (a : ZMod p) : W (v,s)*K (R v s) a*conj (W (u,t)*K (R u t) a)=F v u*(K (R v s) a*conj (K (R u t) a)) := by
      rw [map_mul];dsimp [F];ring
    simp_rw [e];rw [←mul_sum,kernel_cov]
    split_ifs <;> ring
  unfold hurwitzSignedPairDiscrepancy
  rw [sum_filter,sum_product,sum_product,mul_sum,←sum_sub_distrib]
  simp only [hurwitzCenteredRayProfile,map_sum,sum_mul_sum]
  rw [sum_comm (s:=univ) (t:=G)]
  apply sum_congr rfl;intro v _
  rw [sum_comm (s:=univ) (t:=H),mul_sum,←sum_sub_distrib]
  simp only [one_div]
  exact sum_congr rfl (fun u _ => (pair v u).symm)

theorem hurwitz_direction_self_energy (p : ℕ) [Fact p.Prime] (G : Finset (ℕ×ℕ)) (s : Bool)
    (W : HurwitzSignedRay→ℂ) :
    ‖hurwitzSignedPairDiscrepancy p (G×ˢG) s s W‖=∑ a : ZMod p,‖hurwitzCenteredRayProfile p G s W a‖^2 := by
  rw [hurwitz_rectangle_covariance]
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
  exact abs_of_nonneg (sum_nonneg (fun _ _=>sq_nonneg _))

theorem hurwitz_direction_cross_energy (p : ℕ) [Fact p.Prime] (G H : Finset (ℕ×ℕ)) (s t : Bool)
    (W : HurwitzSignedRay→ℂ) :
    ‖hurwitzSignedPairDiscrepancy p (G×ˢH) s t W‖≤
      (‖hurwitzSignedPairDiscrepancy p (G×ˢG) s s W‖+‖hurwitzSignedPairDiscrepancy p (H×ˢH) t t W‖)/2 := by
  rw [hurwitz_direction_self_energy,hurwitz_direction_self_energy,hurwitz_rectangle_covariance,←sum_add_distrib,sum_div]
  apply (norm_sum_le ..).trans
  apply sum_le_sum;intro a _
  rw [norm_mul,Complex.norm_conj]
  nlinarith only [sq_nonneg (‖hurwitzCenteredRayProfile p G s W a‖-‖hurwitzCenteredRayProfile p H t W a‖)]

end YoungWu
end

-- SwapWindow
section
open Finset
open scoped Classical ComplexConjugate
namespace YoungWu

theorem hurwitz_signed_residue_swap (p : ℕ) [Fact p.Prime] (v : ℕ×ℕ) (s : Bool) :
    hurwitzSignedRayResidue p (v.swap,s)=(hurwitzSignedRayResidue p (v,s))⁻¹ := by
  cases s <;> simp [hurwitzSignedRayResidue,inv_div,neg_div]

private theorem kernel_inv (p : ℕ) [Fact p.Prime] (x a : ZMod p) :
    hurwitzResidueKernel p x⁻¹ a=hurwitzResidueKernel p x a⁻¹ := by
  change (if a=x⁻¹ then (1:ℂ) else 0)-(p:ℂ)⁻¹=(if a⁻¹=x then (1:ℂ) else 0)-(p:ℂ)⁻¹
  simp only [inv_eq_iff_eq_inv]

theorem hurwitz_centered_profile_swap (p N : ℕ) [Fact p.Prime] (G : Finset (ℕ×ℕ))
    (sub : G⊆hurwitzUnitRays p N) (s : Bool) (a : ZMod p) :
    hurwitzCenteredRayProfile p (G.image Prod.swap) s (hurwitzSignedRayWeight p N) a=
    hurwitzCenteredRayProfile p G s (hurwitzSignedRayWeight p N) a⁻¹ := by
  unfold hurwitzCenteredRayProfile
  rw [sum_image Prod.swap_injective.injOn]
  apply sum_congr rfl;intro v hv
  rw [hurwitz_signed_weight_swap (sub hv),hurwitz_signed_residue_swap,kernel_inv]

theorem hurwitz_swap_window_energy (p N : ℕ) [Fact p.Prime] (G : Finset (ℕ×ℕ))
    (sub : G⊆hurwitzUnitRays p N) (orient : ∀v∈G,v.2<v.1) {M : ℝ}
    (bound : ∀s : Bool,‖hurwitzSignedPairDiscrepancy p (G×ˢG) s s (hurwitzSignedRayWeight p N)‖≤M)
    (s t : Bool) :
    let U := G∪G.image Prod.swap
    ‖hurwitzSignedPairDiscrepancy p (U×ˢU) s t (hurwitzSignedRayWeight p N)‖≤4*M := by
  intro U
  let W := hurwitzSignedRayWeight p N
  let F (s : Bool) := hurwitzCenteredRayProfile p G s W
  have dd : Disjoint G (G.image Prod.swap) := by
    apply disjoint_left.mpr;intro v hv hd
    obtain ⟨k,h,rfl⟩ := mem_image.mp hd
    exact (orient k h).not_gt (orient k.swap hv)
  have profile (s : Bool) (a : ZMod p) :
      hurwitzCenteredRayProfile p U s W a=F s a+F s a⁻¹ := by
    change (∑ v∈G∪G.image Prod.swap,_)=(∑ v∈G,_)+_
    rw [sum_union dd]
    exact congrArg (_+·) (hurwitz_centered_profile_swap p N G sub s a)
  have self (s : Bool) : ‖hurwitzSignedPairDiscrepancy p (U×ˢU) s s W‖≤4*M := by
    rw [hurwitz_direction_self_energy]
    have two (a : ZMod p) : ‖hurwitzCenteredRayProfile p U s W a‖^2≤2*(‖F s a‖^2+‖F s a⁻¹‖^2) := by
      rw [profile]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2).trans (by nlinarith only [sq_nonneg (‖F s a‖-‖F s a⁻¹‖)])
    have inv_sum : (∑ a : ZMod p,‖F s a⁻¹‖^2)=∑ a : ZMod p,‖F s a‖^2 :=
      Equiv.sum_comp (Equiv.inv (ZMod p)) (fun a=>‖F s a‖^2)
    have h := bound s
    rw [hurwitz_direction_self_energy] at h
    change (∑ a : ZMod p,‖F s a‖^2)≤M at h
    apply (sum_le_sum (fun a _=>two a)).trans
    rw [←mul_sum,sum_add_distrib,inv_sum];linarith
  exact (hurwitz_direction_cross_energy p U U s t W).trans (by linarith only [self s,self t])

end YoungWu
end

-- WindowCoverage
section
open Finset Real
open scoped Classical
namespace YoungWu


theorem hurwitz_symmetric_window_subset (p : ℕ) [Fact p.Prime] (T : ℝ) :
    hurwitzSymmetricWindow p T⊆hurwitzUnitRays p (p^2) := by
  intro z hz
  rcases mem_union.mp hz with h|h
  · exact (mem_filter.mp h).1
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact swap_unit (mem_filter.mp hv).1

theorem hurwitz_symmetric_window_energy {A ε : ℝ} (a0 : 0 ≤ A) (ep : 0<ε) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime],
    let L := 1+log (p:ℝ)
    let U := hurwitzSymmetricWindow p (L^A)
    ∀ s t,‖hurwitzSignedPairDiscrepancy p (U×ˢU) s t (hurwitzSignedRayWeight p (p^2))‖ ≤ C*L^(1+ε) := by
  obtain ⟨D,d0,H⟩ := hurwitz_forward_window_variance a0 ep
  refine ⟨4*D,by positivity,?_⟩
  intro p _ L U s t
  let G := hurwitzForwardWindow p (L^A)
  have h := hurwitz_swap_window_energy p (p^2) G (filter_subset ..) (fun v hv=>(mem_filter.mp hv).2.1) (fun s=>H p s s) s t
  exact h.trans_eq (by dsimp only [L];ring)

theorem hurwitz_missing_symmetric_ray {p : ℕ} [Fact p.Prime] {T : ℝ} (tp : 0<T) (small : T^2 ≤ p)
    {r : ℕ×ℕ} (mem : r∈hurwitzUnitRays p (p^2)) (outside : r∉hurwitzSymmetricWindow p (T^2)) :
    hurwitzOutsideWindow p T (hurwitzRayArea r) := by
  have one {z : ℕ×ℕ} (hm : z∈hurwitzUnitRays p (p^2)) (pos : z.2<z.1) (no : z∉hurwitzForwardWindow p (T^2)) :
      hurwitzOutsideWindow p T (hurwitzRayArea z) := by
    have notw : ¬ HurwitzOrientedWindow p (T^2) z := fun w=>no (mem_filter.mpr ⟨hm,w⟩)
    have kp := (hurwitz_second_ray_facts (mem_filter.mp hm).1).2.1
    obtain ⟨a,b⟩ := hurwitz_oriented_area kp pos
    let d : ℝ := hurwitzLevelArea (hurwitzOrientedLevel z)
    have da : d ≤ hurwitzRayArea z := by dsimp only [d,hurwitzRayArea];exact_mod_cast a
    have db : hurwitzRayArea z ≤ 4*d := by dsimp only [d,hurwitzRayArea];exact_mod_cast b
    by_cases l : (p:ℝ)/(4*T^2) ≤ d
    · apply Or.inr
      have up : ¬d ≤ p*T^2 := fun h=>notw ⟨pos,l,h⟩
      exact (le_of_not_ge up).trans da
    · apply Or.inl
      have lt := (lt_div_iff₀ (show 0<4*T^2 by positivity)).mp (lt_of_not_ge l)
      exact (mul_le_mul_of_nonneg_right db (sq_nonneg _)).trans (by linarith only [lt])
  rcases lt_trichotomy r.2 r.1 with lt|eq|gt
  · exact one mem lt (fun h=>outside (mem_union_left _ h))
  · have co := (hurwitz_second_ray_facts (mem_filter.mp mem).1).2.2.1
    rw [eq] at co
    have e : r.1=1 := by simpa [Nat.Coprime] using co
    exact Or.inl (by simpa [hurwitzRayArea,eq,e] using small)
  · have h := one (swap_unit mem) gt (fun m=>outside (mem_union_right _ (mem_image.mpr ⟨r.swap,m,Prod.swap_swap r⟩)))
    simpa only [hurwitzRayArea,Prod.fst_swap,Prod.snd_swap,Nat.mul_comm r.2 r.1] using h

theorem hurwitz_window_large_conductor (k : ℕ) : ∃ N : ℕ,∀ p≥N,(1+log (p:ℝ))^k ≤ p := by
  let δ : ℝ := 1/(2*((k:ℝ)+1))
  let B := (1+1/δ)^k
  have dp : 0<δ := by dsimp [δ];positivity
  have bp : 0 ≤ B := by dsimp [B];positivity
  refine ⟨⌈B^2⌉₊+1,fun p hp=>?_⟩
  have p1 : 1 ≤ (p:ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have pp := zero_lt_one.trans_le p1
  have d : δ*k ≤ 1/2 := by
    dsimp only [δ];rw [one_div_mul_eq_div,div_le_iff₀ (by positivity : 0<2*((k:ℝ)+1))];linarith
  have b : B ≤ sqrt p := (le_sqrt bp pp.le).mpr ((Nat.le_ceil _).trans (by exact_mod_cast (show ⌈B^2⌉₊ ≤ p by omega)))
  have l : 1+log (p:ℝ) ≤ (1+1/δ)*(p:ℝ)^δ := by
    rw [add_mul,one_mul]
    exact add_le_add (one_le_rpow p1 dp.le) ((log_le_rpow_div pp.le dp).trans_eq (by ring))
  have L0 : 0 ≤ 1+log (p:ℝ) := by linarith [log_nonneg p1]
  apply (pow_le_pow_left₀ L0 l k).trans
  rw [mul_pow,←rpow_mul_natCast pp.le]
  exact (mul_le_mul b ((rpow_le_rpow_of_exponent_le p1 d).trans_eq (sqrt_eq_rpow _).symm)
    (rpow_nonneg pp.le _) (sqrt_nonneg _)).trans_eq (by rw [←sq,sq_sqrt pp.le])

theorem hurwitz_window_extend {F : (p : ℕ) → [Fact p.Prime] → ℝ} (k : ℕ) {C : ℝ} (c0 : 0 ≤ C)
    (large : ∀ (p : ℕ) [Fact p.Prime],(1+log (p:ℝ))^k ≤ p → F p ≤ C) :
    ∃ D : ℝ,0 ≤ D ∧ ∀ (p : ℕ) [Fact p.Prime],F p ≤ D := by
  classical
  obtain ⟨N,H⟩ := hurwitz_window_large_conductor k
  let f (p : ℕ) := if hp : p.Prime then |@F p ⟨hp⟩| else 0
  have pos (p : ℕ) : 0 ≤ f p := by dsimp [f];split <;> positivity
  let B := ∑ p∈range N,f p
  have b0 : 0 ≤ B := sum_nonneg fun p _=>pos p
  refine ⟨B+C,add_nonneg b0 c0,?_⟩
  intro p _
  by_cases big : N ≤ p
  · linarith only [large p (H p big),b0]
  · have s := single_le_sum (fun q (_ : q∈range N)=>pos q) (mem_range.mpr (lt_of_not_ge big))
    change f p ≤ B at s
    rw [show f p=|F p| by simp only [f,dite_eq_left (Fact.out : p.Prime)]] at s
    linarith only [le_abs_self (F p),s,c0]

end YoungWu
end

-- WindowIndependent
section
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu

private theorem independent_full (p N : ℕ) :
    hurwitzIndependentMass p N (hurwitzRayPairs p N)=hurwitzRayPrincipalMass p N := by
  let R := hurwitzUnitRays p N
  let W := hurwitzRaySignTotal p N
  have e : hurwitzRayTotal p N=∑ v∈R,W v := by
    change (∑ i∈R×ˢ(univ:Finset Bool),hurwitzSignedRayWeight p N i)=_
    rw [sum_product];rfl
  unfold hurwitzIndependentMass hurwitzRayPrincipalMass
  rw [e]
  change (∑ z∈R×ˢR,W z.1*conj (W z.2)).re/(p-1:ℕ)=_
  have sep : (∑ z∈R×ˢR,W z.1*conj (W z.2))=(∑ v∈R,W v)*conj (∑ v∈R,W v) := by
    rw [map_sum,sum_mul_sum,sum_product]
  rw [sep,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

private theorem independent_partition (p N : ℕ) (S V : Finset ((ℕ×ℕ)×(ℕ×ℕ))) (sub : V⊆S) :
    hurwitzIndependentMass p N S=hurwitzIndependentMass p N V+hurwitzIndependentMass p N (S\V) := by
  unfold hurwitzIndependentMass
  rw [←add_div,←Complex.add_re,add_comm (∑ _∈V,_),sum_sdiff sub]

private theorem independent_absolute (p : ℕ) (S : Finset ((ℕ×ℕ)×(ℕ×ℕ))) :
    |hurwitzIndependentMass p (p^2) S| ≤ ∑ s : Bool,∑ t : Bool,hurwitzIndependentAbsoluteMass p S s t := by
  rw [hurwitz_independent_mass_signs,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (p-1))]
  unfold hurwitzIndependentAbsoluteMass
  simp only [←sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (Complex.abs_re_le_norm _).trans ((norm_sum_le ..).trans (sum_le_sum (fun s _=>(norm_sum_le ..).trans (sum_le_sum (fun t _=>?_)))))
  exact (norm_sum_le ..).trans_eq (by simp only [norm_mul,Complex.norm_conj])

private theorem principal_over_conductor :
    ∃ C : ℝ,0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime],hurwitzRayPrincipalMass p (p^2)/p ≤ C := by
  obtain ⟨D,d0,H⟩ := hurwitz_signed_ray_sqrt_l1
  refine ⟨8*D^2*7^6,by positivity,?_⟩
  intro p _
  let L := 1+log (p:ℝ)
  have pn := (Fact.out : p.Prime).two_le
  have p1 : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have pp := zero_lt_one.trans_le p1
  have l0 : 0 ≤ L := by dsimp [L];linarith [log_nonneg p1]
  have dn : 0<(p-1:ℕ) := by omega
  have dp := Nat.cast_pos (α:=ℝ).mpr dn
  have pden : (p:ℝ) ≤ 2*(p-1:ℕ) := by exact_mod_cast (show p ≤ 2*(p-1) by omega)
  have W : ‖hurwitzRayTotal p (p^2)‖ ≤ 2*D*sqrt p*L^3 := by
    change ‖∑ i∈hurwitzUnitRays p (p^2)×ˢ(univ:Finset Bool),hurwitzSignedRayWeight p (p^2) i‖ ≤ _
    rw [sum_product,sum_comm]
    exact (norm_sum_le ..).trans ((sum_le_sum (fun s _=>(norm_sum_le ..).trans (H p s))).trans_eq (by rw [Fintype.sum_bool];dsimp only [L];ring))
  have L6 : L^6 ≤ 7^6*(p:ℝ) := by dsimp only [L];convert hurwitz_log_six (by norm_num : (0:ℝ)<1) p1 using 1;norm_num
  unfold hurwitzRayPrincipalMass
  rw [div_le_iff₀ pp,div_le_iff₀ dp]
  apply (pow_le_pow_left₀ (norm_nonneg _) W 2).trans
  rw [show (2*D*sqrt (p:ℝ)*L^3)^2=4*D^2*(sqrt (p:ℝ))^2*L^6 by ring,sq_sqrt pp.le]
  have l := mul_le_mul_of_nonneg_left L6 (show 0 ≤ 4*D^2*p by positivity)
  have d := mul_le_mul_of_nonneg_left pden (show 0 ≤ 4*D^2*(7:ℝ)^6*p by positivity)
  nlinarith only [l,d]

theorem hurwitz_window_independent_principal (j : ℕ) (j6 : 6 ≤ j) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime],
    let U := hurwitzSymmetricWindow p (((1+log (p:ℝ))^j)^2)
    |((p-1:ℕ):ℝ)/p*hurwitzIndependentMass p (p^2) (U×ˢU)-hurwitzRayPrincipalMass p (p^2)| ≤ C := by
  obtain ⟨B,b0,O⟩ := hurwitz_independent_outside
  obtain ⟨D,d0,P⟩ := principal_over_conductor
  apply hurwitz_window_extend (2*j) (C:=4*B+D) (by positivity)
  intro p _ large
  let L := 1+log (p:ℝ)
  let T := L^j
  let U := hurwitzSymmetricWindow p (T^2)
  let V := hurwitzRayPairs p (p^2)
  let S := V\(U×ˢU)
  let F := hurwitzIndependentMass p (p^2) (U×ˢU)
  let Q := hurwitzRayPrincipalMass p (p^2)
  have p1 : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have pp := zero_lt_one.trans_le p1
  have l1 : 1 ≤ L := by dsimp [L];linarith [log_nonneg p1]
  have t1 : 1 ≤ T := one_le_pow₀ l1
  have tp := zero_lt_one.trans_le t1
  have far : T^2 ≤ p := by simpa only [T,L,←pow_mul,Nat.mul_comm j 2] using large
  have isub := hurwitz_symmetric_window_subset p (T^2)
  have sub : U×ˢU⊆V := product_subset_product isub isub
  have o := O p t1 S sdiff_subset (fun z hz=>by
    obtain ⟨m,no⟩ := mem_sdiff.mp hz
    obtain ⟨u,v⟩ := mem_product.mp m
    by_cases h : z.1∈U
    · exact Or.inr (hurwitz_missing_symmetric_ray tp far v (fun m=>no (mem_product.mpr ⟨h,m⟩)))
    · exact Or.inl (hurwitz_missing_symmetric_ray tp far u h))
  have lo := pow_le_pow_right₀ l1 j6
  have row (s t : Bool) : hurwitzIndependentAbsoluteMass p S s t ≤ B := (o s t).trans ((div_le_iff₀ tp).mpr (mul_le_mul_of_nonneg_left lo b0))
  have rest : |hurwitzIndependentMass p (p^2) S| ≤ 4*B := (independent_absolute p S).trans
    ((sum_le_sum (fun s _=>sum_le_sum (fun t _=>row s t))).trans_eq (by simp only [Fintype.sum_bool];ring))
  have split : Q=F+hurwitzIndependentMass p (p^2) S := (independent_full p (p^2)).symm.trans (independent_partition p (p^2) V _ sub)
  have diff : |F-Q| ≤ 4*B := by rw [split,sub_add_cancel_left,abs_neg];exact rest
  have dn : ((p-1:ℕ):ℝ)=(p:ℝ)-1 := by rw [Nat.cast_sub (Fact.out : p.Prime).one_le,Nat.cast_one]
  let r := ((p-1:ℕ):ℝ)/p
  have r0 : 0 ≤ r := by dsimp [r];positivity
  have r1 : r ≤ 1 := by dsimp [r];rw [dn];exact (div_le_one pp).mpr (by linarith)
  have q0 : 0 ≤ Q/p := by dsimp [Q,hurwitzRayPrincipalMass];positivity
  have e : r*F-Q=r*(F-Q)-Q/p := by dsimp [r];rw [dn];field_simp;ring
  change |r*F-Q| ≤ _
  rw [e]
  exact (abs_sub ..).trans ((add_le_add (by rw [abs_mul,abs_of_nonneg r0];exact (mul_le_of_le_one_left (abs_nonneg _) r1).trans diff)
    (by rw [abs_of_nonneg q0];exact P p)))

end YoungWu
end

-- FarRayAbsolute
section
open Real Finset
namespace YoungWu
open private ray_pair_card from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers

theorem hurwitz_far_ray_absolute_decay {τ : ℝ} (tp : 0<τ) : ∃ E : ℝ,0≤E ∧ ∀ (p : ℕ) [Fact p.Prime] (S : Finset ((ℕ×ℕ)×(ℕ×ℕ))),
    S⊆hurwitzRayPairs p (p^2) →
    (∀ z∈S,(p:ℝ)^(1+τ)≤hurwitzRayArea z.1 ∨ (p:ℝ)^(1+τ)≤hurwitzRayArea z.2) →
    hurwitzRayAbsoluteBucket p (p^2) S≤E*(p:ℝ)^(-(3:ℝ)) := by
  obtain ⟨A,ap,H⟩ := hurwitz_signed_ray_sharp_decay (J:=12/τ) (by positivity)
  obtain ⟨D,dp,Z⟩ := hurwitz_signed_ray_decay_strong
  refine ⟨4*A*D,by positivity,fun p _ S sub far => ?_⟩
  have pp := Nat.cast_pos (α:=ℝ).mpr (Fact.out : p.Prime).pos
  have p1 : (1:ℝ)≤p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have l0 : 0≤1+log (p:ℝ) := by linarith [log_nonneg p1]
  have q1 {v : ℕ×ℕ} (hv : v∈hurwitzUnitRays p (p^2)) : 1≤hurwitzRayArea v := by
    obtain ⟨h,k,_,_⟩ := hurwitz_second_ray_facts (mem_filter.mp hv).1
    dsimp [hurwitzRayArea];exact_mod_cast (Nat.mul_pos h k)
  let E := (p:ℝ)^(-(12:ℝ))
  have e0 : 0≤E := rpow_nonneg pp.le _
  have any {v} (hv : v∈hurwitzUnitRays p (p^2)) (s : Bool) : ‖hurwitzSignedRayWeight p (p^2) (v,s)‖≤D*p := by
    apply (Z p hv s).trans
    apply (mul_le_of_le_one_right (by positivity) (min_le_left ..)).trans
    apply (div_le_self (by positivity) (one_le_sqrt.mpr (q1 hv))).trans
    exact mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos pp]) dp
  have large {v} (hv : v∈hurwitzUnitRays p (p^2)) (s : Bool) (hf : (p:ℝ)^(1+τ)≤hurwitzRayArea v) :
      ‖hurwitzSignedRayWeight p (p^2) (v,s)‖≤A*E := by
    let q := hurwitzRayArea v
    have qp := zero_lt_one.trans_le (q1 hv)
    have b : (p:ℝ)/q ≤ (p:ℝ)^(-τ) := by
      apply (div_le_iff₀ qp).mpr
      calc
        (p:ℝ) = (p:ℝ)^(-τ)*(p:ℝ)^(1+τ) := by rw [←rpow_add pp,show -τ+(1+τ)=1 by ring,rpow_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left hf (rpow_nonneg pp.le _)
    have one := b.trans (rpow_le_one_of_one_le_of_nonpos p1 (neg_nonpos.mpr tp.le))
    have a := H p hv s
    change _≤A*(1+max 0 (log ((p:ℝ)/q)))/sqrt q*min 1 (((p:ℝ)/q)^(12/τ)) at a
    rw [max_eq_left (log_nonpos (div_nonneg pp.le qp.le) one),add_zero,mul_one] at a
    have exp : ((p:ℝ)/q)^(12/τ)≤E :=
      (rpow_le_rpow (div_nonneg pp.le qp.le) b (by positivity : (0:ℝ)≤12/τ)).trans_eq (by rw [←rpow_mul pp.le];congr 1;field_simp)
    exact a.trans (mul_le_mul (div_le_self ap (one_le_sqrt.mpr (q1 hv))) ((min_le_right ..).trans exp)
      (le_min zero_le_one (rpow_nonneg (div_nonneg pp.le qp.le) _)) ap)
  have prod (z) (hz : z∈S) (s t : Bool) :
      ‖hurwitzSignedRayWeight p (p^2) (z.1,s)‖*‖hurwitzSignedRayWeight p (p^2) (z.2,t)‖≤(A*D)*(E*p) := by
    obtain ⟨v,w⟩ := mem_product.mp (sub hz)
    rcases far z hz with h|h
    · exact (mul_le_mul (large v s h) (any w t) (norm_nonneg _) (mul_nonneg ap e0)).trans_eq (by ring)
    · exact (mul_le_mul (any v s) (large w t h) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have row (s t : Bool) : (∑ z∈S.filter (fun z => hurwitzSignedRayResidue p (z.1,s)=hurwitzSignedRayResidue p (z.2,t)),
      ‖hurwitzSignedRayWeight p (p^2) (z.1,s)‖*‖hurwitzSignedRayWeight p (p^2) (z.2,t)‖)≤(A*D)*(p:ℝ)^(-(3:ℝ)) := by
    let T := S.filter (fun z => hurwitzSignedRayResidue p (z.1,s)=hurwitzSignedRayResidue p (z.2,t))
    have card : (T.card:ℝ)≤(p:ℝ)^8 := by
      have b := (card_le_card ((filter_subset ..).trans sub : T⊆hurwitzRayPairs p (p^2))).trans (ray_pair_card p (p^2))
      exact_mod_cast b.trans_eq ((pow_mul p 2 4).symm)
    apply (sum_le_sum (fun z hz => prod z (mem_filter.mp hz).1 s t)).trans
    rw [sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right card (by positivity)).trans_eq
    have pw : (p:ℝ)^8*E*p=(p:ℝ)^(-(3:ℝ)) := by
      dsimp only [E];rw [←rpow_natCast (p:ℝ) 8,←rpow_add pp,←rpow_add_one pp.ne'];norm_num
    calc
      _= (A*D)*((p:ℝ)^8*E*p) := by ring
      _ = _ := by rw [pw]
  unfold hurwitzRayAbsoluteBucket
  apply (sum_le_sum (fun s _ => sum_le_sum (fun t _ => row s t))).trans_eq
  simp only [Fintype.sum_bool];ring

theorem hurwitz_far_ray_absolute : ∃ E : ℝ,0≤E ∧ ∀ (p : ℕ) [Fact p.Prime] (S : Finset ((ℕ×ℕ)×(ℕ×ℕ))),
    S⊆hurwitzRayPairs p (p^2) →
    (∀ z∈S,(p:ℝ)^(15/14:ℝ)≤hurwitzRayArea z.1 ∨ (p:ℝ)^(15/14:ℝ)≤hurwitzRayArea z.2) →
    hurwitzRayAbsoluteBucket p (p^2) S≤E := by
  obtain ⟨E,ep,H⟩ := hurwitz_far_ray_absolute_decay (by norm_num : (0:ℝ)<1/14)
  refine ⟨E,ep,fun p _ S sub far => ?_⟩
  have u := H p S sub (by rw [show (1:ℝ)+1/14=15/14 by norm_num];exact far)
  have p1 : (1:ℝ)≤p := by exact_mod_cast (Fact.out : p.Prime).one_le
  exact u.trans (mul_le_of_le_one_right ep (rpow_le_one_of_one_le_of_nonpos p1 (by norm_num)))

end YoungWu
end

-- DistinctOutside
section
open Finset Real
open scoped Classical
namespace YoungWu
open private cross_area from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass
open private absolute_split from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass

private theorem primitive_le_raw (z : (ℕ×ℕ)×(ℕ×ℕ)) :
    hurwitzPrimitiveCrossArea z≤hurwitzRayArea z.1*hurwitzRayArea z.2 := by
  rw [←cross_area]
  let q := hurwitzCrossProducts z
  exact mul_le_mul (Nat.cast_le.mpr (Nat.div_le_self q.1 (hurwitzCrossContent q)))
    (Nat.cast_le.mpr (Nat.div_le_self q.2 (hurwitzCrossContent q))) (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem core_of_middle (p : ℕ) [Fact p.Prime] {z : (ℕ×ℕ)×(ℕ×ℕ)} (pair : z∈hurwitzRayPairs p (p^2))
    (ne : z.1≠z.2) (low : ¬hurwitzPrimitiveCrossArea z≤(p:ℝ)^(27/14:ℝ))
    (far : ¬((p:ℝ)^(15/14:ℝ)≤hurwitzRayArea z.1 ∨ (p:ℝ)^(15/14:ℝ)≤hurwitzRayArea z.2)) :
    z∈hurwitzCoreRayPairs p := by
  have p1 : (1:ℝ)≤p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have pp := zero_lt_one.trans_le p1
  have small {a b : ℝ} (b0 : 0≤b) (s : a≤(p:ℝ)^(6/7:ℝ)) (l : b≤(p:ℝ)^(15/14:ℝ)) :
      a*b≤(p:ℝ)^(27/14:ℝ) := (mul_le_mul s l b0 (rpow_nonneg pp.le _)).trans_eq (by rw [←rpow_add pp];norm_num)
  have left : ¬hurwitzSmallRay p z.1 := fun s => low ((primitive_le_raw z).trans
    (small (Nat.cast_nonneg _) s (le_of_not_ge (fun e => far (Or.inr e)))))
  have right : ¬hurwitzSmallRay p z.2 := fun s => low ((primitive_le_raw z).trans
    ((mul_comm ..).le.trans (small (Nat.cast_nonneg _) s (le_of_not_ge (fun e => far (Or.inl e))))))
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨pair,ne,left,right⟩,
    (rpow_le_rpow_of_exponent_le p1 (by norm_num : (13/7:ℝ)≤27/14)).trans_lt (lt_of_not_ge low)⟩

theorem hurwitz_absolute_partition (p N : ℕ) [Fact p.Prime] (S U V : Finset ((ℕ×ℕ)×(ℕ×ℕ)))
    (P : ((ℕ×ℕ)×(ℕ×ℕ))→Prop) (u : ∀ z,z∈U ↔ z∈S ∧ P z) (v : ∀ z,z∈V ↔ z∈S ∧ ¬P z) :
    hurwitzRayAbsoluteBucket p N U + hurwitzRayAbsoluteBucket p N V = hurwitzRayAbsoluteBucket p N S := by
  have a : S.filter P=U := Finset.ext (fun z => mem_filter.trans (u z).symm)
  have b : S.filter (fun z => ¬P z)=V := Finset.ext (fun z => mem_filter.trans (v z).symm)
  rw [←a,←b]
  exact absolute_split p N S P

set_option maxHeartbeats 400000 in

theorem hurwitz_distinct_outside_absolute :
    ∃ j : ℕ,6≤j ∧ ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime] {T : ℝ},(1+log (p:ℝ))^j≤T →
    ∀ (S : Finset ((ℕ×ℕ)×(ℕ×ℕ))),S⊆hurwitzRayPairs p (p^2) →
      (∀ z∈S,z.1≠z.2 ∧ (hurwitzOutsideWindow p T (hurwitzRayArea z.1) ∨ hurwitzOutsideWindow p T (hurwitzRayArea z.2))) →
      hurwitzRayAbsoluteBucket p (p^2) S≤C := by
  obtain ⟨C,K,cp,raw⟩ := hurwitz_raw_box_uniform
  obtain ⟨D,dp,U⟩ := hurwitz_outside_raw_boxes cp raw
  obtain ⟨A,ap,V⟩ := hurwitz_primitive_absolute_bucket_saving (by norm_num : (0:ℝ)<1/28)
  obtain ⟨F,fp,B⟩ := hurwitz_far_ray_absolute
  let j := max 6 (K+4)
  refine ⟨j,le_max_left ..,A+F+D,by positivity,?_⟩
  intro p _ T th S sub ok
  let L := 1+log (p:ℝ)
  have pp := (Fact.out : p.Prime).pos
  have p1 : (1:ℝ)≤p := by exact_mod_cast pp
  have l1 : 1≤L := by dsimp [L];linarith [log_nonneg p1]
  have t1 : 1≤T := (one_le_pow₀ (n:=j) l1).trans th
  let low (z : (ℕ×ℕ)×(ℕ×ℕ)) := hurwitzPrimitiveCrossArea z≤(p:ℝ)^(27/14:ℝ)
  let far (z : (ℕ×ℕ)×(ℕ×ℕ)) := (p:ℝ)^(15/14:ℝ)≤hurwitzRayArea z.1 ∨ (p:ℝ)^(15/14:ℝ)≤hurwitzRayArea z.2
  let P := S.filter low
  let Q := S.filter (fun z => ¬low z)
  let Y := Q.filter far
  let Z := Q.filter (fun z => ¬far z)
  have lo : hurwitzRayAbsoluteBucket p (p^2) P≤A := by
    have g := V p (by norm_num : (0:ℝ)≤1/28) P (by
      intro z hz
      obtain ⟨m,l⟩ := mem_filter.mp hz
      exact ⟨sub m,(ok z m).1,by rw [show (2:ℝ)-2*(1/28)=27/14 by norm_num]; exact l⟩)
    simpa only [neg_add_cancel,rpow_zero,mul_one] using g
  have f : hurwitzRayAbsoluteBucket p (p^2) Y≤F := B p Y ((filter_subset ..).trans ((filter_subset ..).trans sub))
    (fun _ hz => (mem_filter.mp hz).2)
  have c : hurwitzRayAbsoluteBucket p (p^2) Z≤D := by
    have g := U p t1 Z (by
      intro z hz
      obtain ⟨m,nf⟩ := mem_filter.mp hz
      obtain ⟨mh,nl⟩ := mem_filter.mp m
      exact ⟨core_of_middle p (sub mh) (ok z mh).1 nl nf,(ok z mh).2⟩)
    have pw : L^(K+4)≤T := (pow_le_pow_right₀ l1 (le_max_right 6 (K+4))).trans th
    exact g.trans ((div_le_iff₀ (zero_lt_one.trans_le t1)).mpr (mul_le_mul_of_nonneg_left pw dp))
  have e := hurwitz_absolute_partition p (p^2) S P Q low (fun _ => mem_filter) (fun _ => mem_filter)
  have g := hurwitz_absolute_partition p (p^2) Q Y Z far (fun _ => mem_filter) (fun _ => mem_filter)
  exact e.ge.trans ((add_le_add lo (g.ge.trans (add_le_add f c))).trans_eq (add_assoc A F D).symm)

end YoungWu
end

-- SwapMass
section
open Finset
open scoped Classical ComplexConjugate
namespace YoungWu

theorem hurwitz_signed_window_mass (p N : ℕ) [Fact p.Prime] (S : Finset ((ℕ×ℕ)×(ℕ×ℕ))) :
    (∑ s : Bool,∑ t : Bool,hurwitzSignedPairDiscrepancy p S s t (hurwitzSignedRayWeight p N)).re=
    (hurwitzRayBucket p N S).re-((p-1:ℕ):ℝ)/(p:ℝ)*hurwitzIndependentMass p N S := by
  have pp := (Fact.out : p.Prime).two_le
  have pos : (0:ℝ)<(p-1:ℕ) := by exact_mod_cast (show 0<p-1 by omega)
  let W := hurwitzSignedRayWeight p N
  let F := ∑ s : Bool,∑ t : Bool,∑ z∈S,W (z.1,s)*conj (W (z.2,t))
  have h : (∑ s : Bool,∑ t : Bool,hurwitzSignedPairDiscrepancy p S s t W)=
      hurwitzRayBucket p N S-(1/(p:ℂ))*F := by
    simp only [hurwitzSignedPairDiscrepancy,hurwitzRayBucket,sum_sub_distrib,←mul_sum,F,W]
  rw [h,hurwitz_independent_mass_signs,Complex.sub_re]
  change _-((1/(p:ℂ))*F).re=_-((p-1:ℕ):ℝ)/(p:ℝ)*(F.re/(p-1:ℕ))
  congr 1
  rw [show (1/(p:ℂ))=((1/(p:ℝ):ℝ):ℂ) by simp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  field_simp [pos.ne']

theorem hurwitz_window_diagonal_absolute (p N : ℕ) [Fact p.Prime] (U : Finset (ℕ×ℕ)) :
    hurwitzRayAbsoluteBucket p N ((U×ˢU).filter (fun z=>z.1=z.2))≤
    2*(∑ s : Bool,∑ v∈U,‖hurwitzSignedRayWeight p N (v,s)‖^2) := by
  let Z := (U×ˢU).filter (fun z=>z.1=z.2)
  let F (v : ℕ×ℕ) (s : Bool) := ‖hurwitzSignedRayWeight p N (v,s)‖
  let L (s : Bool) := ∑ v∈U,(F v s)^2
  have row (s t : Bool) : (∑ z∈Z.filter (fun z=>hurwitzSignedRayResidue p (z.1,s)=hurwitzSignedRayResidue p (z.2,t)),
      F z.1 s*F z.2 t)≤(L s+L t)/2 := by
    have all := sum_le_sum_of_subset_of_nonneg (filter_subset (s:=Z) (fun z=>hurwitzSignedRayResidue p (z.1,s)=hurwitzSignedRayResidue p (z.2,t)))
      (f:=fun z=>F z.1 s*F z.2 t) (fun z _ _=>mul_nonneg (norm_nonneg _) (norm_nonneg _))
    apply all.trans
    have eq : (∑ z∈Z,F z.1 s*F z.2 t)=∑ v∈U,F v s*F v t := by
      dsimp only [Z];rw [sum_filter,sum_product];apply sum_congr rfl;intro v hv;simp [hv]
    rw [eq];dsimp only [L];rw [←sum_add_distrib,sum_div];apply sum_le_sum;intro v _
    nlinarith only [sq_nonneg (F v s-F v t)]
  apply (sum_le_sum (fun s _=>sum_le_sum (fun t _=>row s t))).trans_eq
  change (∑ s : Bool,∑ t : Bool,(L s+L t)/2)=2*(∑ s : Bool,L s)
  rw [Fintype.sum_bool,Fintype.sum_bool,Fintype.sum_bool,Fintype.sum_bool];ring

private theorem distinct_parts {α : Type*} [DecidableEq α] (A T : Finset α) (sub : T⊆A)
    (eq_ : α→Prop) (F : Finset α→ℂ)
    (part : ∀ Q (P : α→Prop),F (Q.filter P)+F (Q.filter (fun z=>¬P z))=F Q) :
    (F (A.filter (fun z=>¬eq_ z))).re=(F T).re+
      (F (A.filter (fun z=>¬eq_ z ∧ z∉T))).re-(F (T.filter eq_)).re := by
  let O := A.filter (fun z=>¬eq_ z)
  have f := part O (fun z=>z∈T)
  have g := part T eq_
  have i : O.filter (fun z=>z∈T)=T.filter (fun z=>¬eq_ z) := by
    ext z;simp only [O,mem_filter];constructor
    · rintro ⟨⟨_,n⟩,t⟩;exact ⟨t,n⟩
    · rintro ⟨t,n⟩;exact ⟨⟨sub t,n⟩,t⟩
  have o : O.filter (fun z=>z∉T)=A.filter (fun z=>¬eq_ z ∧ z∉T) := by ext z;simp only [O,mem_filter,and_assoc]
  have fc : F (O.filter (fun z=>z∈T))+F (O.filter (fun z=>z∉T))=F O := by
    apply Eq.trans _ f
    exact congrArg₂ (·+·) (congrArg F (by ext z;simp only [mem_filter])) (congrArg F (by ext z;simp only [mem_filter]))
  have f' : F (T.filter (fun z=>¬eq_ z))+F (A.filter (fun z=>¬eq_ z ∧ z∉T))=F O :=
    (congrArg₂ (·+·) (congrArg F i.symm) (congrArg F o.symm)).trans fc
  have a := congrArg Complex.re f';have b := congrArg Complex.re g
  simp only [Complex.add_re] at a b
  change (F O).re=_
  linarith only [a,b]

theorem hurwitz_full_distinct_window_bound (p : ℕ) [Fact p.Prime] (U : Finset (ℕ×ℕ))
    (sub : U⊆hurwitzUnitRays p (p^2)) {M D B E : ℝ}
    (inside : ∀s t : Bool,‖hurwitzSignedPairDiscrepancy p (U×ˢU) s t (hurwitzSignedRayWeight p (p^2))‖≤M)
    (diag : (∑ s : Bool,∑ v∈U,‖hurwitzSignedRayWeight p (p^2) (v,s)‖^2)≤D)
    (outside : hurwitzRayAbsoluteBucket p (p^2) ((hurwitzRayPairs p (p^2)).filter (fun z=>z.1≠z.2 ∧ z∉U×ˢU))≤B)
    (principal : |((p-1:ℕ):ℝ)/(p:ℝ)*hurwitzIndependentMass p (p^2) (U×ˢU)-hurwitzRayPrincipalMass p (p^2)|≤E) :
    |(hurwitzRayBucket p (p^2) ((hurwitzRayPairs p (p^2)).filter (fun z=>z.1≠z.2))).re-
      hurwitzRayPrincipalMass p (p^2)|≤4*M+2*D+B+E := by
  let N := p^2
  let A := hurwitzRayPairs p N
  let O := A.filter (fun z=>z.1≠z.2)
  let T := U×ˢU
  let Z := T.filter (fun z=>z.1=z.2)
  let X := A.filter (fun z=>z.1≠z.2 ∧ z∉T)
  let P := ((p-1:ℕ):ℝ)/(p:ℝ)*hurwitzIndependentMass p N T
  let W := hurwitzSignedRayWeight p N
  let F := hurwitzRayBucket p N
  have reform (O' X' Z' : Finset ((ℕ×ℕ)×(ℕ×ℕ))) (ho : O=O') (hx : X=X') (hz : Z=Z')
      (h : (F O').re=(F T).re+(F X').re-(F Z').re) : (F O).re=(F T).re+(F X).re-(F Z).re := by
    rw [ho,hx,hz];exact h
  have change_ : (F O).re=(F T).re+(F X).re-(F Z).re := by
    apply reform _ _ _ _ _ _ (distinct_parts A T (product_subset_product sub sub) (fun z=>z.1=z.2) F (hurwitz_ray_bucket_partition p N))
    all_goals (ext z; simp only [O,X,Z,mem_filter])
  have small : |(F T).re-P|≤4*M := by
    have e := hurwitz_signed_window_mass p N T
    change |(hurwitzRayBucket p N T).re-((p-1:ℕ):ℝ)/(p:ℝ)*hurwitzIndependentMass p N T|≤_
    rw [←e]
    apply (Complex.abs_re_le_norm _).trans
    apply (norm_sum_le ..).trans ((sum_le_sum (fun s _=>(norm_sum_le ..).trans (sum_le_sum (fun t _=>inside s t)))).trans_eq ?_)
    simp;ring
  have z : |(F Z).re|≤2*D := (Complex.abs_re_le_norm _).trans ((hurwitz_ray_bucket_le_absolute ..).trans
    ((hurwitz_window_diagonal_absolute p N U).trans (mul_le_mul_of_nonneg_left diag (by norm_num))))
  have o : |(F X).re|≤B := (Complex.abs_re_le_norm _).trans ((hurwitz_ray_bucket_le_absolute ..).trans outside)
  change |(F O).re-hurwitzRayPrincipalMass p N|≤_
  change |P-hurwitzRayPrincipalMass p N|≤E at principal
  rw [change_,abs_le];rw [abs_le] at small z o principal
  constructor <;> linarith only [small.1,small.2,z.1,z.2,o.1,o.2,principal.1,principal.2]

end YoungWu
end

-- DistinctPrincipalShape
section
open Finset Real
open scoped Classical
namespace YoungWu

theorem hurwitz_distinct_principal_shape {ε : ℝ} (ep : 0<ε) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime],
    |(hurwitzFullDistinct p).re-hurwitzRayPrincipalMass p (p^2)| ≤ C*(1+log (p:ℝ))^(1+ε) := by
  obtain ⟨j,j6,B,b0,Out⟩ := hurwitz_distinct_outside_absolute
  let A : ℝ := 2*j
  have a0 : 0 ≤ A := by dsimp [A];positivity
  obtain ⟨C,c0,En⟩ := hurwitz_symmetric_window_energy a0 ep
  obtain ⟨D,d0,Di⟩ := hurwitz_forward_window_diagonal a0 ep
  obtain ⟨E,e0,Fl⟩ := hurwitz_window_independent_principal j j6
  let W (p : ℕ) [Fact p.Prime] := hurwitzSymmetricWindow p (((1+log (p:ℝ))^j)^2)
  let S (p : ℕ) [Fact p.Prime] := (hurwitzRayPairs p (p^2)).filter (fun z=>z.1≠z.2 ∧ z∉(W p)×ˢ(W p))
  have big (p : ℕ) [Fact p.Prime] (large : (1+log (p:ℝ))^(2*j) ≤ p) :
      hurwitzRayAbsoluteBucket p (p^2) (S p) ≤ B := by
    let L := 1+log (p:ℝ)
    let T := L^j
    have lp : 0<L := by dsimp [L];linarith [log_nonneg (show 1 ≤ (p:ℝ) by exact_mod_cast (Fact.out : p.Prime).one_le)]
    have tp : 0<T := pow_pos lp _
    have far : T^2 ≤ p := by simpa only [T,L,←pow_mul,Nat.mul_comm j 2] using large
    apply Out p (T:=T) le_rfl (S p) (filter_subset ..)
    intro z hz
    obtain ⟨m,ne,no⟩ := mem_filter.mp hz
    obtain ⟨x,y⟩ := mem_product.mp m
    refine ⟨ne,?_⟩
    by_cases v : z.1∈W p
    · exact Or.inr (hurwitz_missing_symmetric_ray tp far y (fun w=>no (mem_product.mpr ⟨v,w⟩)))
    · exact Or.inl (hurwitz_missing_symmetric_ray tp far x v)
  obtain ⟨F,f0,Tail⟩ := hurwitz_window_extend (F:=fun p _=>hurwitzRayAbsoluteBucket p (p^2) (S p)) (2*j) b0 big
  refine ⟨4*C+4*D+F+E,by positivity,?_⟩
  intro p _
  let L := 1+log (p:ℝ)
  have l1 : 1 ≤ L := by dsimp [L];linarith [log_nonneg (show 1 ≤ (p:ℝ) by exact_mod_cast (Fact.out : p.Prime).one_le)]
  have lp := zero_lt_one.trans_le l1
  have e : L^A=(L^j)^2 := by
    dsimp only [A]
    rw [mul_comm,Real.rpow_mul lp.le,Real.rpow_natCast,Real.rpow_two]
  let X := L^(1+ε)
  have x1 : 1 ≤ X := one_le_rpow l1 (by linarith)
  have en (s t : Bool) : ‖hurwitzSignedPairDiscrepancy p (W p×ˢW p) s t (hurwitzSignedRayWeight p (p^2))‖ ≤ C*X := by
    have h := En p s t
    change ‖hurwitzSignedPairDiscrepancy p (hurwitzSymmetricWindow p (L^A)×ˢhurwitzSymmetricWindow p (L^A)) s t _‖ ≤ _ at h
    rwa [e] at h
  have di (s : Bool) : (∑ v∈W p,‖hurwitzSignedRayWeight p (p^2) (v,s)‖^2) ≤ D*X := by
    have h := Di p s
    change (∑ v∈hurwitzSymmetricWindow p (L^A),_) ≤ _ at h
    rwa [e] at h
  have diag : (∑ s : Bool,∑ v∈W p,‖hurwitzSignedRayWeight p (p^2) (v,s)‖^2) ≤ 2*D*X :=
    (sum_le_sum (fun s _=>di s)).trans_eq (by rw [Fintype.sum_bool];ring)
  have bound := hurwitz_full_distinct_window_bound p (W p) (hurwitz_symmetric_window_subset ..) en diag (Tail p) (Fl p)
  exact bound.trans (by change 4*(C*X)+2*(2*D*X)+F+E ≤ (4*C+4*D+F+E)*X;nlinarith only [le_mul_of_one_le_right f0 x1,le_mul_of_one_le_right e0 x1])

end YoungWu
end

-- WuCentralCoefficients
section
open Complex Real
open scoped ComplexConjugate
namespace YoungWu
open private parity_two from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass
open private deriv_real_on_real from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass
open private radial_numerator_derivative gamma_log from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass

private theorem real_derivative (f : ℂ→ℂ) (h : ∀ y : ℝ,((f (y:ℂ)).re:ℂ)=f (y:ℂ)) (a:ℝ) :
    ((deriv f (a:ℂ)).re:ℂ)=deriv f (a:ℂ) := by
  by_cases d : DifferentiableAt ℂ f (a:ℂ)
  · exact Complex.ext rfl (by simpa using (deriv_real_on_real d h).symm)
  · simp [deriv_zero_of_not_differentiableAt d]

private theorem zeta_real (y:ℝ) : ((riemannZeta (y:ℂ)).re:ℂ)=riemannZeta (y:ℂ) := by
  rw [←Complex.conj_eq_iff_re,←riemannZeta_conj,Complex.conj_ofReal]

private theorem jet_one (f : ℂ→ℂ) : hurwitzWuTaylorCoefficient f 1=deriv f 0 := by
  simp [hurwitzWuTaylorCoefficient,iteratedDeriv_one]

private theorem jet_two (f : ℂ→ℂ) : hurwitzWuTaylorCoefficient f 2=deriv (deriv f) 0/2 := by
  simp [hurwitzWuTaylorCoefficient,iteratedDeriv_succ,Nat.factorial]

private theorem gamma_coefficient (κ : ℕ) :
    2*hurwitzWuTaylorCoefficient (hurwitzWuGammaLog κ) 1=
      ((hurwitzRadialConstant κ).re:ℂ)-2*(Real.eulerMascheroniConstant:ℂ) := by
  have rc : ((hurwitzRadialConstant κ).re:ℂ)=hurwitzRadialConstant κ :=
    Complex.ext rfl (by simpa using (hurwitz_radial_constant_im κ).symm)
  rw [jet_one,rc,hurwitzRadialConstant,radial_numerator_derivative,add_sub_cancel_left]
  exact (hurwitz_wu_gamma_log_data κ).2.2.2.trans (gamma_log _ (by simp;linarith [Nat.cast_nonneg (α:=ℝ) κ])).symm

private theorem source_real (κ : ℕ) :
    let Z:=Real.pi^2/6
    let a:=(deriv riemannZeta 2).re
    let b:=(deriv (deriv riemannZeta) 2).re
    let u:=(hurwitzRadialConstant κ).re
    let γ:=eulerMascheroniConstant
    let η:=hurwitzStieltjes 1
    let q:=hurwitzWuSourceJet hurwitzWuPoleLog hurwitzWuEulerLog (hurwitzWuGammaLog κ)
    (2*hurwitzWuTaylorCoefficient (hurwitzWuGammaLog κ) 1+2*q.v=((u+2*γ-2*a/Z:ℝ):ℂ)) ∧
    (q.b+2*q.c=((-η-γ^2/2-b/Z+(a/Z)^2:ℝ):ℂ)) := by
  intro Z a b u γ η q
  have ze : (Z:ℂ)=riemannZeta 2 := by simp only [Z,riemannZeta_two,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat]
  have za : (a:ℂ)=deriv riemannZeta 2 := by simpa [a] using real_derivative riemannZeta zeta_real 2
  have zb : (b:ℂ)=deriv (deriv riemannZeta) 2 := by simpa [b] using real_derivative (deriv riemannZeta) (real_derivative _ zeta_real) 2
  constructor
  · dsimp only [q,hurwitzWuSourceJet]
    rw [gamma_coefficient,jet_one,jet_one,hurwitz_wu_pole_log_data.2.2.2.1,hurwitz_wu_euler_log_data.2.2.2.1,←ze,←za]
    push_cast;dsimp only [u,γ];ring
  · dsimp only [q,hurwitzWuSourceJet]
    rw [jet_two,jet_two,hurwitz_wu_pole_log_quadratic,hurwitz_wu_euler_log_data.2.2.2.2,←ze,←za,←zb]
    push_cast;dsimp only [γ,η];ring

private noncomputable def realShift (κ:ℕ) := (hurwitzRadialConstant κ).re+2*eulerMascheroniConstant-
  2*(deriv riemannZeta 2).re/(Real.pi^2/6)

private theorem physical_coeff (κ:ℕ) :
    let Z:=Real.pi^2/6
    let d:=-hurwitzStieltjes 1-eulerMascheroniConstant^2/2-(deriv (deriv riemannZeta) 2).re/Z+
      ((deriv riemannZeta 2).re/Z)^2
    (realShift κ^2/2+2*d)/Z=hurwitzParityModelCoeffs κ 2 := by
  intro Z d
  have zp : Z≠0 := by dsimp [Z];positivity
  have ze : (Z:ℂ)=riemannZeta 2 := by simp only [Z,riemannZeta_two,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat]
  have za : ((deriv riemannZeta 2).re:ℂ)=deriv riemannZeta 2 := by simpa using real_derivative riemannZeta zeta_real 2
  have zb : ((deriv (deriv riemannZeta) 2).re:ℂ)=deriv (deriv riemannZeta) 2 := by simpa using real_derivative (deriv riemannZeta) (real_derivative _ zeta_real) 2
  have s1 : (deriv riemannZeta 2/(riemannZeta 2)^2).re=(deriv riemannZeta 2).re/Z^2 := by
    conv_lhs => rw [←ze,←za,←Complex.ofReal_pow,←Complex.ofReal_div,Complex.ofReal_re]
  have s2 : (2*(deriv riemannZeta 2)^2/(riemannZeta 2)^3-deriv (deriv riemannZeta) 2/(riemannZeta 2)^2).re=
      2*(deriv riemannZeta 2).re^2/Z^3-(deriv (deriv riemannZeta) 2).re/Z^2 := by
    conv_lhs => rw [←za,←zb,←ze]
    norm_cast
  rw [parity_two,s1,s2,show 6/Real.pi^2=1/Z by dsimp [Z];ring]
  dsimp only [d,realShift]
  change ((_-2*_/Z)^2/2+2*_)/Z=_
  field_simp [zp];ring

private theorem split_quartic (q : HurwitzWuLogJet) (g Z x : ℂ) :
    let F (t : ℂ):=hurwitzWuClosedQuartic q (t+g)/Z
    let d:=g+2*q.v
    let b:=q.b+2*q.c
    let a4:=(1/12)/Z
    let a3:=(d/3)/Z
    let a2:=(d^2/2+2*b)/Z
    F x=a4*x^4+a3*x^3+a2*x^2+(F 1-F 0-a4-a3-a2)*x+F 0 := by
  dsimp only [hurwitzWuClosedQuartic];ring

private noncomputable def parityCubic (κ:ℕ) := realShift κ/3/(Real.pi^2/6)
private noncomputable def parityLinear (κ:ℕ) := hurwitzWuParityMain κ 1-hurwitzWuParityMain κ 0-
  ((1/(2*Real.pi^2):ℝ):ℂ)-(parityCubic κ:ℂ)-(hurwitzParityModelCoeffs κ 2:ℂ)

private theorem parity_split (κ:ℕ) (x:ℂ) :
    hurwitzWuParityMain κ x=((1/(2*Real.pi^2):ℝ):ℂ)*x^4+(parityCubic κ:ℂ)*x^3+
    (hurwitzParityModelCoeffs κ 2:ℂ)*x^2+parityLinear κ*x+hurwitzWuParityMain κ 0 := by
  let Z:=Real.pi^2/6
  let a:=(deriv riemannZeta 2).re
  let b:=(deriv (deriv riemannZeta) 2).re
  let D:=-hurwitzStieltjes 1-eulerMascheroniConstant^2/2-b/Z+(a/Z)^2
  let g:=2*hurwitzWuTaylorCoefficient (hurwitzWuGammaLog κ) 1
  let q:=hurwitzWuSourceJet hurwitzWuPoleLog hurwitzWuEulerLog (hurwitzWuGammaLog κ)
  have ze : (Z:ℂ)=riemannZeta 2 := by simp only [Z,riemannZeta_two,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat]
  have d1 : g+2*q.v=(realShift κ:ℂ):=(source_real κ).1
  have d2 : q.b+2*q.c=(D:ℂ):=(source_real κ).2
  have c4 : (1/12:ℂ)/riemannZeta 2=((1/(2*Real.pi^2):ℝ):ℂ) := by
    rw [riemannZeta_two];push_cast;ring
  have c3 : ((g+2*q.v)/3)/riemannZeta 2=(parityCubic κ:ℂ) := by
    rw [d1,←ze];norm_cast
  have c2 : ((g+2*q.v)^2/2+2*(q.b+2*q.c))/riemannZeta 2=(hurwitzParityModelCoeffs κ 2:ℂ) := by
    rw [d1,d2,←ze];exact_mod_cast physical_coeff κ
  have split:=split_quartic q g (riemannZeta 2) x
  dsimp only at split
  rw [c4,c3,c2] at split
  exact split

noncomputable def hurwitzWuCandidateLinear : ℂ := (parityLinear 0+parityLinear 1)/2
end YoungWu
end

-- SameSlopeReflection
section
open Complex MeasureTheory
namespace YoungWu

private theorem gammaC_nonzero {s : ℂ} (hp : 0<s.re) : Gammaℂ s≠0 := by
  rw [←Gammaℝ_mul_Gammaℝ_add_one]
  exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos hp) (Gammaℝ_ne_zero_of_re_pos (by simp;linarith))

private theorem beta_C {a b : ℂ} (ap : 0<a.re) (bp : 0<b.re) :
    betaIntegral a b=Gammaℂ a*Gammaℂ b/(2*Gammaℂ (a+b)) := by
  let T:=(2:ℂ)*(Real.pi:ℂ)
  have tn : T≠0:=mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have cp : T^(-(a+b))=T^(-a)*T^(-b) := by rw [neg_add,Complex.cpow_add _ _ tn]
  have nz (u:ℂ) : T^u≠0 := (Complex.cpow_ne_zero_iff).mpr (Or.inl tn)
  rw [betaIntegral_eq_Gamma_mul_div _ _ ap bp]
  simp only [Gammaℂ_def]
  change _= (2*T^(-a)*Gamma a)*(2*T^(-b)*Gamma b)/(2*(2*T^(-(a+b))*Gamma (a+b)))
  rw [cp];field_simp [nz,Gamma_ne_zero_of_re_pos (by simpa using add_pos ap bp : 0<(a+b).re)]

private theorem gammaC_pair (b : ℂ) : Gammaℂ b*Gammaℂ (1-b)*Complex.sin ((Real.pi:ℂ)*b)=2 ∨
    Complex.sin ((Real.pi:ℂ)*b)=0 := by
  by_cases nz : Complex.sin ((Real.pi:ℂ)*b)=0
  · exact Or.inr nz
  left
  let T:=(2:ℂ)*(Real.pi:ℂ)
  have tn : T≠0:=mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have phase : T^(-b)*T^(-(1-b))=T⁻¹ := by rw [←Complex.cpow_add _ _ tn,show -b+ -(1-b)= -1 by ring,Complex.cpow_neg_one]
  unfold Gammaℂ
  change (2*T^(-b)*Gamma b)*(2*T^(-(1-b))*Gamma (1-b))*Complex.sin ((Real.pi:ℂ)*b)=2
  rw [show (2*T^(-b)*Gamma b)*(2*T^(-(1-b))*Gamma (1-b))=4*(T^(-b)*T^(-(1-b)))*(Gamma b*Gamma (1-b)) by ring,
    phase,Complex.Gamma_mul_Gamma_one_sub]
  dsimp only [T]
  field_simp [nz,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero];ring

private theorem delta_beta {b : ℂ} (bp : 0<b.re) (bl : b.re<1/2) :
    let χ:=Gammaℝ (2*b)/Gammaℝ (1-2*b)
    χ*betaIntegral b (1-2*b)=Gammaℂ b^2/4 ∧
    χ*betaIntegral b b=Gammaℂ b^2*Complex.cos ((Real.pi:ℂ)*b)/2 := by
  intro χ
  have d : 0<(1-2*b).re := by simp;linarith
  have b1 : 0<(1-b).re := by simp;linarith
  have notzero (z : ℂ) (zp:0<z.re) (zp':0<(1-z).re) : Complex.sin ((Real.pi:ℂ)*z)≠0 := by
    intro n
    have g:=Complex.Gamma_mul_Gamma_one_sub z
    rw [n,div_zero] at g
    exact (mul_ne_zero (Gamma_ne_zero_of_re_pos zp) (Gamma_ne_zero_of_re_pos zp')) g
  have sb:=notzero b bp b1
  have p:= (gammaC_pair b).resolve_right sb
  have dd:=Gammaℝ_one_sub_mul_Gammaℝ_one_add (1-2*b)
  rw [show 1-(1-2*b)=2*b by ring,show 1+(1-2*b)=(1-2*b)+1 by ring,
    show (Real.pi:ℂ)*(1-2*b)/2=(Real.pi:ℂ)/2-(Real.pi:ℂ)*b by ring,Complex.cos_pi_div_two_sub] at dd
  have ss:=Gammaℝ_one_sub_mul_Gammaℝ_one_add (2*b)
  rw [show 1+2*b=(2*b)+1 by ring,show (Real.pi:ℂ)*(2*b)/2=(Real.pi:ℂ)*b by ring] at ss
  have cn : Complex.cos ((Real.pi:ℂ)*b)≠0 := by
    intro e;rw [e,inv_zero] at ss
    exact (mul_ne_zero (Gammaℝ_ne_zero_of_re_pos d) (Gammaℝ_ne_zero_of_re_pos (by simp;linarith))) ss
  have dx:=Gammaℝ_ne_zero_of_re_pos d
  have bx:=Gammaℝ_ne_zero_of_re_pos (by simp;linarith : 0<(2*b).re)
  have db:=gammaC_nonzero b1
  have pair : Gammaℂ b*Gammaℂ (1-b)=2*(Complex.sin ((Real.pi:ℂ)*b))⁻¹ := by
    rw [←div_eq_mul_inv,eq_div_iff sb];exact p
  have ss1 : Gammaℝ (1-2*b)*Gammaℝ (2*b+1)*Complex.cos ((Real.pi:ℂ)*b)=1 := by rw [ss,inv_mul_cancel₀ cn]
  constructor
  · rw [beta_C bp d,show b+(1-2*b)=1-b by ring,←Gammaℝ_mul_Gammaℝ_add_one (1-2*b)]
    dsimp only [χ]
    field_simp [dx,db]
    linear_combination (norm := ring_nf) Gammaℂ b * (4*dd-2*pair)
  · rw [beta_C bp bp,show b+b=2*b by ring,←Gammaℝ_mul_Gammaℝ_add_one (2*b)]
    dsimp only [χ]
    have d2:=Gammaℝ_ne_zero_of_re_pos (by simp;linarith : 0<(2*b+1).re)
    field_simp [dx,bx,d2]
    linear_combination (norm := ring_nf) -(Gammaℂ b)^2*ss1

private theorem gamma_half_angle (v : ℂ) (vl : v.re<1) (vp : -1<v.re) :
    (Gammaℝ (1-v)*Gammaℝ (1+v))^2*(1+Complex.cos ((Real.pi:ℂ)*v))=2 := by
  have half:=Gammaℝ_one_sub_mul_Gammaℝ_one_add v
  have cn : Complex.cos ((Real.pi:ℂ)*v/2)≠0 := by
    intro e;rw [e,inv_zero] at half
    apply (mul_ne_zero (Gammaℝ_ne_zero_of_re_pos (by simp;linarith)) (Gammaℝ_ne_zero_of_re_pos (by simp;linarith))) half
  rw [half,show (Real.pi:ℂ)*v=2*((Real.pi:ℂ)*v/2) by ring,Complex.cos_two_mul]
  ring_nf
  field_simp [cn]

private theorem parity_arch {b : ℂ} (bp : 0<b.re) (bl : b.re<1/2) :
    let χ:=Gammaℝ (2*b)/Gammaℝ (1-2*b)
    let d:=betaIntegral b (1-2*b)
    let s:=betaIntegral b b
    (χ*(d+s/2)*Gammaℝ (1-b)^2=Gammaℝ b^2/2) ∧
    (χ*(d-s/2)*Gammaℝ (2-b)^2=Gammaℝ (1+b)^2/2) := by
  intro χ d s
  obtain ⟨hd,hs⟩:=delta_beta bp bl
  change χ*d=_ at hd
  change χ*s=_ at hs
  have bp' : -1<b.re := by linarith
  have bl' : b.re<1 := by linarith
  have a:=gamma_half_angle b bl' bp'
  have c:=gamma_half_angle (1-b) (by simp;linarith) (by simp;linarith)
  rw [show 1-(1-b)=b by ring,show 1+(1-b)=2-b by ring,
    show (Real.pi:ℂ)*(1-b)=(Real.pi:ℂ)-(Real.pi:ℂ)*b by ring,Complex.cos_pi_sub] at c
  constructor
  · rw [mul_add,←mul_div_assoc,hd,hs,←Gammaℝ_mul_Gammaℝ_add_one,add_comm b 1]
    linear_combination (norm := ring_nf) Gammaℝ b^2*a/4
  · rw [mul_sub,←mul_div_assoc,hd,hs,←Gammaℝ_mul_Gammaℝ_add_one,add_comm b 1]
    linear_combination (norm := ring_nf) Gammaℝ (1+b)^2*c/4

private theorem combine_kernel (χ η Z m g e t v u : ℂ) (zn : Z≠0) (row : χ*η*v^2=u^2/2) :
    χ*m/Z*(η*(2*Z*(e*(v/g)^2/t))^2)=
      -((2*Z*(e*(v/g)^2/t))*(2*m*(e*(u/g)^2/(-t))))/2 := by
  calc
    _=(4*m*Z*e^2*(g⁻¹)^4*(t⁻¹)^2*v^2)*(χ*η*v^2) := by
      field_simp [zn];ring
    _=_ := by rw [row];simp only [div_eq_mul_inv,inv_neg];ring

theorem hurwitz_same_slope_reflection {w : ℂ} (wp : 0<w.re) (wh : w.re<1/2) :
    let b:=(1/2:ℂ)-w
    let d:=betaIntegral b (2*w)
    let s:=betaIntegral b b
    let A:=hurwitzRadialKernel 0 1 w
    let B:=hurwitzRadialKernel 1 1 w
    let R:=(A+B)/2
    let S:=(A-B)/2
    riemannZeta (2*w)/riemannZeta (1+2*w)*(2*d*(R^2+S^2)+2*s*R*S)=
    -(A*hurwitzRadialKernel 0 1 (-w)+B*hurwitzRadialKernel 1 1 (-w))/2 := by
  intro b d s A B R S
  have bp : 0<b.re := by dsimp [b];simp;linarith
  have bl : b.re<1/2 := by dsimp [b];simp;linarith
  have two : 2*w=1-2*b := by dsimp [b];ring
  have oy : 0<(2*b).re := by simp;linarith
  have ox : 0<(2*w).re := by simp;linarith
  have zn := riemannZeta_ne_zero_of_one_lt_re (s:=1+2*w) (by simp;linarith)
  have on : w≠0 := fun h=>by rw [h] at wp;exact lt_irrefl _ wp
  have c (z : ℂ) (hz : 0<z.re) : z≠0 := fun h=>by rw [h] at hz;exact lt_irrefl _ hz
  let χ:=Gammaℝ (2*b)/Gammaℝ (1-2*b)
  have functional : riemannZeta (2*w)=χ*riemannZeta (1-2*w) := by
    rw [riemannZeta_def_of_ne_zero (c _ ox),two,completedRiemannZeta_one_sub,
      show 1-(1-2*b)=2*b by ring,riemannZeta_def_of_ne_zero (c _ oy)]
    dsimp only [χ]
    field_simp [Gammaℝ_ne_zero_of_re_pos oy]
  obtain ⟨even,odd⟩:=parity_arch bp bl
  change χ*(betaIntegral b (1-2*b)+s/2)*_=_ at even
  change χ*(betaIntegral b (1-2*b)-s/2)*_=_ at odd
  rw [←two] at even odd
  have signs : 2*d*(R^2+S^2)+2*s*R*S=(d+s/2)*A^2+(d-s/2)*B^2 := by dsimp [R,S];ring
  have ea : (1/2:ℂ)+w=1-b := by dsimp [b];ring
  have oa : (1/2:ℂ)+ -w=b := by dsimp [b];ring
  have eb : (1-b)+1=2-b := by ring
  rw [signs,functional]
  dsimp only [A,B,hurwitzRadialKernel,hurwitzSecondIntegrand,hurwitzSecondNumerator,Nat.cast_zero,Nat.cast_one,add_zero,Complex.ofReal_one]
  simp only [Nat.cast_zero,Nat.cast_one,add_zero,Complex.one_cpow,mul_one,neg_sq,ea,oa,eb,add_comm b 1]
  rw [show 1+2*(-w)=1-2*w by ring,mul_add]
  have a:=combine_kernel χ (d+s/2) (riemannZeta (1+2*w)) (riemannZeta (1-2*w)) (Gammaℝ (1/2)) (Complex.exp (w^2)) w _ _ zn even
  have c:=combine_kernel χ (d-s/2) (riemannZeta (1+2*w)) (riemannZeta (1-2*w)) (Gammaℝ (1/2+1)) (Complex.exp (w^2)) w _ _ zn odd
  rw [a,c];ring

noncomputable def hurwitzSameSlopeKernel (w : ℂ) :=
  let b:=(1/2:ℂ)-w
  let d:=betaIntegral b (2*w)
  let s:=betaIntegral b b
  let A:=hurwitzRadialKernel 0 1 w
  let B:=hurwitzRadialKernel 1 1 w
  let R:=(A+B)/2
  let S:=(A-B)/2
  riemannZeta (2*w)/riemannZeta (1+2*w)*(2*d*(R^2+S^2)+2*s*R*S)

private theorem radial_reflected_product (κ : ℕ) {x : ℝ} (xp : 0<x) (xl : x<1/2) :
    Integrable (fun t:ℝ=>hurwitzRadialKernel κ 1 (vertical x t)*hurwitzRadialKernel κ 1 (-vertical x t)) := by
  obtain ⟨C,cp,est⟩:=hurwitz_radial_strip_bound κ xp xl
  have side (v : ℝ) (vx : v=x ∨ v= -x) :
      Continuous (fun t=>hurwitzRadialKernel κ 1 (vertical v t)) ∧
      ∀ t,‖hurwitzRadialKernel κ 1 (vertical v t)‖≤C*Real.exp (-(1/2)*t^2) := by
    have va : |v|=x := by rcases vx with rfl | rfl <;> simp [abs_of_pos xp]
    have low : -x≤v:=by rcases vx with rfl | rfl <;>linarith
    have upp : v≤1:=by rcases vx with rfl | rfl <;>linarith
    have hh : -(1/2)<v:=by linarith
    have n (t:ℝ) : x≤‖vertical v t‖ := by simpa only [vertical_re,va] using Complex.abs_re_le_norm (vertical v t)
    constructor
    · apply continuous_iff_continuousAt.mpr;intro t
      have vcont : Continuous (vertical v) := by unfold vertical;fun_prop
      have na:= (hurwitz_radial_numerator_analytic (κ:=κ) (y:=1) (by norm_num) (z:=vertical v t) (by simpa only [vertical_re] using hh)).continuousAt
      have neq (u : ℝ) := norm_pos_iff.mp (xp.trans_le (n u))
      exact ((na.div (continuousAt_id.pow 2) (pow_ne_zero _ (neq t))).comp vcont.continuousAt).congr
        (Filter.Eventually.of_forall (fun u=>hurwitz_radial_kernel_regular (neq u)))
    · intro t;simpa using est (y:=1) (by norm_num) v t low upp (n t)
  have l:=side x (Or.inl rfl)
  have r:=side (-x) (Or.inr rfl)
  have e (t:ℝ) : -(vertical x t)=vertical (-x) (-t) := by unfold vertical;push_cast;ring
  simp_rw [e]
  have meas := (l.1.mul (r.1.comp continuous_neg)).aestronglyMeasurable (μ:=volume)
  have gauss : Integrable (fun t:ℝ=>Real.exp (-(1/2)*t^2)) := integrable_exp_neg_mul_sq (by norm_num)
  apply (gauss.const_mul (C*C)).mono' meas (.of_forall ?_)
  intro t
  have re := r.2 (-t)
  rw [neg_sq] at re
  have rt : ‖hurwitzRadialKernel κ 1 (vertical (-x) (-t))‖≤C := re.trans
    (mul_le_of_le_one_right cp (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])))
  change ‖hurwitzRadialKernel κ 1 (vertical x t)*hurwitzRadialKernel κ 1 (vertical (-x) (-t))‖≤_
  rw [norm_mul]
  exact (mul_le_mul (l.2 t) rt (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem hurwitz_same_slope_contour {x : ℝ} (xp : 0<x) (xl : x<1/2) :
    Integrable (fun t=>hurwitzSameSlopeKernel (vertical x t)) ∧
    (∫ t:ℝ,hurwitzSameSlopeKernel (vertical x t))=
    -((∫ t:ℝ,hurwitzRadialKernel 0 1 (vertical x t)*hurwitzRadialKernel 0 1 (-(vertical x t)))+
      (∫ t:ℝ,hurwitzRadialKernel 1 1 (vertical x t)*hurwitzRadialKernel 1 1 (-(vertical x t))))/2 := by
  have e (t:ℝ) := hurwitz_same_slope_reflection (w:=vertical x t) (by simpa only [vertical_re] using xp) (by simpa only [vertical_re] using xl)
  have a:=radial_reflected_product 0 xp xl
  have b:=radial_reflected_product 1 xp xl
  simp_rw [hurwitzSameSlopeKernel,e]
  constructor
  · exact (a.add b).neg.div_const _
  · rw [integral_div,integral_neg,integral_add a b]

end YoungWu
end
