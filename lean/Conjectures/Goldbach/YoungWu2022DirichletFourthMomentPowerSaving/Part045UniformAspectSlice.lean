import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part041HeckeSmoothRadial
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part042HeckeBoundaryMass
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part035HaarAspectWindow
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part037HeckeRealBump
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part023HeckeParameterProfile
import Mathlib.Analysis.Calculus.MeanValue
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part036SwitchedPrimeBox
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part043HeckeCongruenceSlice
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part010PowerWindow
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part031HeckeSphereLattices
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part030RadialMellinPair
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part040RealAngularCut

-- UniformAspectSlice
section
open Real MeasureTheory Set
namespace YoungWu
open private chord_domain from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part030RadialMellinPair

set_option maxHeartbeats 1000000 in
noncomputable def hurwitzAspectGain (R:ℝ):ℝ:=Real.exp (-|log R|/4)

set_option maxHeartbeats 1000000 in
theorem hurwitz_aspect_gain_inv (R:ℝ):hurwitzAspectGain R⁻¹=hurwitzAspectGain R:=by
  rw [hurwitzAspectGain,hurwitzAspectGain,Real.log_inv,abs_neg]

set_option maxHeartbeats 1000000 in
private theorem shape {R:ℝ} (rp:0<R):R*hurwitzRatioDecay R=hurwitzAspectGain R:=by
  rw [hurwitzAspectGain,hurwitzRatioDecay,←Real.exp_log rp]
  by_cases lo:R≤1
  · rw [Real.exp_log rp,ite_eq_left lo,abs_of_nonpos (log_nonpos rp.le lo),Real.rpow_def_of_pos rp,←Real.exp_log rp]
    rw [Real.log_exp,←Real.exp_add];congr 1;ring
  · rw [Real.exp_log rp,ite_eq_right lo,abs_of_pos (log_pos (lt_of_not_ge lo)),Real.rpow_def_of_pos rp,←Real.exp_log rp]
    rw [Real.log_exp,←Real.exp_add];congr 1;ring

set_option maxHeartbeats 1000000 in
theorem hurwitz_uniform_aspect_slice (d:Bool):∃C:ℝ,0≤C ∧ ∀s t:Bool,∀{R y:ℝ},0<R→0<y→
    ‖hurwitzAspectSlice d s t R y‖≤C*hurwitzAspectGain R*y^(-(1/2):ℝ) ∧
    ‖deriv (hurwitzAspectSlice d s t R) y‖≤C*hurwitzAspectGain R*y^(-(3/2):ℝ):=by
  obtain ⟨B,b0,H⟩:=hurwitz_ratio_physical_bounds
  let J:=∫a in hurwitzUnitChordDomain d,hurwitzChordEnvelope d a
  let C:=B*|J|
  refine ⟨C,mul_nonneg b0 (abs_nonneg _),?_⟩
  intro s t R y rp yp
  let q:=B*(y^(-(3/2):ℝ)*hurwitzRatioDecay R)
  have gd:0≤hurwitzRatioDecay R:=by unfold hurwitzRatioDecay;split <;> exact Real.rpow_nonneg rp.le _
  have q0:0≤q:=mul_nonneg b0 (mul_nonneg (Real.rpow_nonneg yp.le _) gd)
  have cap (f:ℝ→ℂ) (bd:∀a∈hurwitzUnitChordDomain d,‖f a‖≤q*hurwitzChordEnvelope d a):
      ‖∫a in hurwitzUnitChordDomain d,f a‖≤q*|J|:=by
    have h:=norm_integral_le_of_norm_le ((hurwitz_chord_envelope_integrable d).const_mul q) ((ae_restrict_mem (μ:=volume) (chord_domain d)).mono bd)
    rw [MeasureTheory.integral_const_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left (le_abs_self J) q0)
  let A:=fun a=>hurwitzChordRadialPair d s t y a R
  let D:=fun a=>hurwitzChordRadialDerivative d s t y a R
  have cA:‖∫a in hurwitzUnitChordDomain d,A a‖≤q*|J|:=cap A (fun a ha=>(H d s t yp ha rp).1.trans_eq (by dsimp only [q];ring))
  have cD:‖∫a in hurwitzUnitChordDomain d,D a‖≤q*|J|:=cap D (fun a ha=>(H d s t yp ha rp).2.trans_eq (by dsimp only [q];ring))
  have val:hurwitzAspectSlice d s t R y=(y:ℂ)*((R:ℂ)*∫a in hurwitzUnitChordDomain d,A a):=by
    rw [hurwitzAspectSlice];apply congrArg ((y:ℂ)*·)
    rw [←MeasureTheory.integral_const_mul]
    apply setIntegral_congr_fun (chord_domain d);intro a _
    dsimp only [A]
    unfold hurwitzChordRadialPair hurwitzChordPartnerUnit
    have sc (z:ℂ):(R:ℂ)*(z/(R:ℂ))=z:=by field_simp [Complex.ofReal_ne_zero.mpr rp.ne']
    rw [sc];simp only [mul_div_assoc,mul_assoc]
  obtain ⟨_,_,der⟩:=hurwitz_aspect_slice_derivative d s t rp
  have eq:deriv (hurwitzAspectSlice d s t R) y=(R:ℂ)*(∫a in hurwitzUnitChordDomain d,D a):=(der yp).1.deriv
  have dr:R*(q*|J|)=C*hurwitzAspectGain R*y^(-(3/2):ℝ):=by rw [←shape rp];dsimp only [q,C];ring
  have power:y*y^(-(3/2):ℝ)=y^(-(1/2):ℝ):=by
    calc
      _=y^(1:ℝ)*y^(-(3/2):ℝ):=by rw [Real.rpow_one]
      _=_:=by rw [←Real.rpow_add yp];norm_num
  rw [val,eq];simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos yp,abs_of_pos rp]
  refine ⟨(mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cA rp.le) yp.le).trans_eq ?_,(mul_le_mul_of_nonneg_left cD rp.le).trans_eq dr⟩
  rw [dr,←power];ring

end YoungWu
end

-- ShortPowerTails
section
open Finset Real MeasureTheory
namespace YoungWu

private theorem grid {a b : ℕ} (ab : a≤b) (f : ℝ→ℝ) (anti : AntitoneOn f (Set.Icc (a:ℝ) b)) :
    (∑i∈Ioc a b,f (i:ℝ))≤∫x in (a:ℝ)..b,f x := by
  have cut : Ioc a b=Ico (a+1) (b+1):=by ext i;simp only [mem_Ioc,mem_Ico];omega
  rw [cut,←sum_Ico_add' (fun k:ℕ=>f k) a b 1]
  exact anti.sum_le_integral_Ico ab

private theorem power_anti {a b γ : ℝ} (ap : 0<a) (g0 : γ≤0) :
    AntitoneOn (fun x:ℝ=>x^γ) (Set.Icc a b) :=
  fun _ hx _ _ xy=>rpow_le_rpow_of_nonpos (ap.trans_le hx.1) xy g0

theorem hurwitz_short_power_prefix (N : ℕ) :
    (∑i∈Icc 1 N,(i:ℝ)^(-(3/4):ℝ))≤4*(N:ℝ)^(1/4:ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl|np
  · simp
  have eq : Icc 1 N=insert 1 (Ioc 1 N):=by ext i;simp only [mem_Icc,mem_insert,mem_Ioc];omega
  rw [eq,sum_insert (by simp)]
  have q:=grid (a:=1) (b:=N) np _ (power_anti (by norm_num) (by norm_num : -(3/4:ℝ)≤0))
  rw [integral_rpow (Or.inl (by norm_num : -(1:ℝ)< -(3/4:ℝ)))] at q
  norm_num only [Nat.cast_one,one_rpow,show -(3/4:ℝ)+1=1/4 by norm_num] at *
  linarith only [q]

theorem hurwitz_short_power_tail {L N : ℕ} (lp : 0<L) :
    (∑i∈Ioc L N,(i:ℝ)^(-(3/2):ℝ))≤2*(L:ℝ)^(-(1/2):ℝ) := by
  by_cases le:L≤N
  · have lr:=Nat.cast_pos (α:=ℝ).mpr lp
    have q:=grid le _ (power_anti lr (by norm_num : -(3/2:ℝ)≤0))
    have nz : (0:ℝ)∉Set.uIcc (L:ℝ) N := by rw [Set.uIcc_of_le (Nat.cast_le.mpr le)];intro h;exact lr.not_ge h.1
    rw [integral_rpow (Or.inr ⟨by norm_num,nz⟩)] at q
    norm_num only [show -(3/2:ℝ)+1= -(1/2) by norm_num] at q
    linarith only [q,rpow_nonneg (Nat.cast_nonneg (α:=ℝ) N) (-(1/2):ℝ)]
  · rw [Ioc_eq_empty (by omega),sum_empty];positivity

theorem hurwitz_short_mesh_small {p : ℕ} (pp : 0<p) {r : ℝ} (rp : 0≤r) :
    (∑h∈Icc 1 ⌊r*p⌋₊,((h:ℝ)/p)^(-(3/4):ℝ))/p≤4*r^(1/4:ℝ) := by
  have pr:=Nat.cast_pos (α:=ℝ).mpr pp
  let N:=⌊r*p⌋₊
  have cut : (N:ℝ)≤r*p := Nat.floor_le (mul_nonneg rp pr.le)
  simp_rw [Real.div_rpow (Nat.cast_nonneg (α:=ℝ) _) pr.le,←sum_div]
  have q:=hurwitz_short_power_prefix N
  have a:=rpow_le_rpow (Nat.cast_nonneg (α:=ℝ) N) cut (by norm_num : 0≤(1/4:ℝ))
  rw [mul_rpow rp pr.le] at a
  apply (div_le_iff₀ pr).mpr
  apply (div_le_iff₀ (rpow_pos_of_pos pr _)).mpr
  have powers : (p:ℝ)*(p:ℝ)^(-(3/4):ℝ)=(p:ℝ)^(1/4:ℝ) := by
    rw [mul_comm (p:ℝ),←Real.rpow_add_one pr.ne'];norm_num
  apply q.trans ((mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ)≤4)).trans_eq ?_)
  rw [←powers];ring

theorem hurwitz_short_mesh_large {p N : ℕ} (pp : 0<p) {R : ℝ} (large : 2≤R) :
    (∑h∈Ioc ⌊R*p⌋₊ N,((h:ℝ)/p)^(-(3/2):ℝ))/p≤4*R^(-(1/2):ℝ) := by
  have pr:=Nat.cast_pos (α:=ℝ).mpr pp
  have p1 : 1≤(p:ℝ):=by exact_mod_cast pp
  have rp : 0<R:=by linarith only [large]
  let L:=⌊R*p⌋₊
  have gap:=Nat.lt_floor_add_one (R*p)
  have q : (R*p)/2≤(L:ℝ) := by
    have rp2 : (2:ℝ)≤R*p := (le_mul_of_one_le_right rp.le p1).trans' large
    dsimp only [L];linarith only [gap,rp2]
  have lp : 0<L:=Nat.cast_pos.mp ((half_pos (mul_pos rp pr)).trans_le q)
  have h:=hurwitz_short_power_tail (N:=N) lp
  have a:=rpow_le_rpow_of_nonpos (half_pos (mul_pos rp pr)) q (by norm_num : -(1/2:ℝ)≤0)
  rw [div_rpow (mul_nonneg rp.le pr.le) (by norm_num),mul_rpow rp.le pr.le] at a
  have c : (1:ℝ)/2≤(2:ℝ)^(-(1/2):ℝ) := by
    calc _=(2:ℝ)^(-(1:ℝ)):=by rw [rpow_neg_one];ring
         _≤_:=rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have first : (L:ℝ)^(-(1/2):ℝ)≤2*(R^(-(1/2):ℝ)*(p:ℝ)^(-(1/2):ℝ)) := by
    apply a.trans;apply (div_le_iff₀ (rpow_pos_of_pos (by norm_num) _)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left c (mul_nonneg (rpow_nonneg rp.le (-(1/2):ℝ)) (rpow_nonneg pr.le (-(1/2):ℝ)))]
  simp_rw [Real.div_rpow (Nat.cast_nonneg (α:=ℝ) _) pr.le,←sum_div]
  apply (div_le_iff₀ pr).mpr
  apply (div_le_iff₀ (rpow_pos_of_pos pr _)).mpr
  have powers : (p:ℝ)*(p:ℝ)^(-(3/2):ℝ)=(p:ℝ)^(-(1/2):ℝ) := by
    rw [mul_comm (p:ℝ),←Real.rpow_add_one pr.ne'];norm_num
  apply h.trans ((mul_le_mul_of_nonneg_left first (by norm_num : (0:ℝ)≤2)).trans_eq ?_)
  rw [←powers];ring

end YoungWu
end

-- FixedHeightEnvelope
section
open Real Finset
open scoped ComplexConjugate
namespace YoungWu
open private layer_inj from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part042HeckeBoundaryMass

noncomputable def hurwitzHeightSupport (p k l : ℕ) (n : ℤ) (s : Bool) :=
  hurwitzPrimitiveDeterminantPoints k l ((p:ℤ)*n) s k (p^2/k) l (p^2/l)

noncomputable def hurwitzHeightWeight (p k l : ℕ) (w z : Bool) (i : ℕ×ℕ) :=
  hurwitzSieveUnitWeight p k w i.1*conj (hurwitzSieveUnitWeight p l z i.2)

noncomputable def hurwitzHeightMass (p k l : ℕ) (n : ℤ) (s w z : Bool) :=
  ∑i∈hurwitzHeightSupport p k l n s,hurwitzHeightWeight p k l w z i

theorem hurwitz_height_projection_inj {p k l : ℕ} (kp : 0<k) (lp : 0<l) (n : ℤ) (s : Bool) :
    let S:=hurwitzHeightSupport p k l n s
    Set.InjOn (Prod.fst:ℕ×ℕ→ℕ) (S:Set (ℕ×ℕ)) ∧ Set.InjOn (Prod.snd:ℕ×ℕ→ℕ) (S:Set (ℕ×ℕ)) := by
  intro S
  constructor
  · intro u hu v hv;exact (layer_inj kp lp ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)).1
  · intro u hu v hv;exact (layer_inj kp lp ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)).2

private theorem row_bounds {p k l : ℕ} (pp : 0<p) (kp : 0<k) (lp : 0<l) {n : ℤ} (s : Bool)
    {i : ℕ×ℕ} (hi : i∈hurwitzHeightSupport p k l n s) :
    let x:=(i.1:ℝ)/p;let y:=(i.2:ℝ)/p;let D:=max (k:ℝ) l
    0<x ∧ 0<y ∧ |(n:ℝ)|≤D*x+D*y ∧ x≤|(n:ℝ)|+D*y ∧ y≤|(n:ℝ)|+D*x := by
  intro x y D
  have pr:=Nat.cast_pos (α:=ℝ).mpr pp
  obtain ⟨m,h⟩:=mem_filter.mp hi
  obtain ⟨a,b⟩:=mem_product.mp m
  have xp : 0<x:=div_pos (Nat.cast_pos.mpr (kp.trans (mem_Ioc.mp (mem_filter.mp a).1).1)) pr
  have yp : 0<y:=div_pos (Nat.cast_pos.mpr (lp.trans (mem_Ioc.mp (mem_filter.mp b).1).1)) pr
  have e : (l:ℝ)*x+(if s then (k:ℝ)*y else -(k*y))=n := by
    dsimp only [x,y];unfold hurwitzDeterminantForm hurwitzDetSign at h
    cases s <;> simp only [Bool.false_eq_true,ite_true,ite_false,mul_neg] at h ⊢
    all_goals field_simp;exact_mod_cast h
  have d₁:=mul_le_mul_of_nonneg_right (le_max_right (k:ℝ) l) xp.le
  have d₂:=mul_le_mul_of_nonneg_right (le_max_left (k:ℝ) l) yp.le
  have lb:=le_mul_of_one_le_left xp.le (show (1:ℝ)≤l by exact_mod_cast lp)
  have kb:=le_mul_of_one_le_left yp.le (show (1:ℝ)≤k by exact_mod_cast kp)
  have l0:=mul_nonneg (Nat.cast_nonneg (α:=ℝ) l) xp.le
  have k0:=mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) yp.le
  refine ⟨xp,yp,?_,?_,?_⟩
  all_goals cases s <;> simp only [Bool.false_eq_true,ite_true,ite_false] at e
  all_goals dsimp only [D];try rw [abs_le]
  all_goals first | constructor <;> linarith only [e,d₁,d₂,lb,kb,l0,k0] | linarith only [e,d₁,d₂,lb,kb,l0,k0,le_abs_self (n:ℝ),neg_le_abs (n:ℝ)]

private theorem weight_bound {p k l : ℕ} (pp : 0<p) (kp : 0<k) (lp : 0<l) {i : ℕ×ℕ}
    {G : ℝ} (g0 : 0≤G) (H : ∀ s : Bool,∀{u:ℝ},0<u→‖hurwitzNormalizedSignedProfile s u‖≤G*u^(-(3/4):ℝ))
    (xp : 0<(i.1:ℝ)/p) (yp : 0<(i.2:ℝ)/p) (w z : Bool) :
    (p:ℝ)*‖hurwitzHeightWeight p k l w z i‖≤G^2*(((i.1:ℝ)/p)^(-(3/4):ℝ)*((i.2:ℝ)/p)^(-(3/4):ℝ)) := by
  by_cases hu:p∣i.1
  · simp [hurwitzHeightWeight,hurwitzSieveUnitWeight,hu];positivity
  by_cases ju:p∣i.2
  · simp [hurwitzHeightWeight,hurwitzSieveUnitWeight,ju];positivity
  have q:=congrArg norm (hurwitz_layer_grid_weight pp w z ((k,l),i))
  simp only [hurwitzHeightWeight,hurwitzSieveUnitWeight,ite_eq_right hu,ite_eq_right ju]
  change ‖(p:ℂ)*(hurwitzMellinSignedRayWeight p ((i.1,k),w)*conj (hurwitzMellinSignedRayWeight p ((i.2,l),z)))‖= _ at q
  rw [norm_mul,Complex.norm_natCast] at q
  rw [q]
  change ‖hurwitzNormalizedSignedProfile w ((k:ℝ)*i.1/p)*conj (hurwitzNormalizedSignedProfile z ((l:ℝ)*i.2/p))‖≤_
  rw [norm_mul,Complex.norm_conj,mul_div_assoc,mul_div_assoc]
  have each {t:ℝ} (tp : 0<t) {j:ℕ} (jp:0<j) (s:Bool) : ‖hurwitzNormalizedSignedProfile s (j*t)‖≤G*t^(-(3/4):ℝ) := by
    exact (H s (mul_pos (Nat.cast_pos.mpr jp) tp)).trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos tp
      (le_mul_of_one_le_left tp.le (by exact_mod_cast jp)) (by norm_num)) g0)
  exact (mul_le_mul (each xp kp w) (each yp lp z) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem hurwitz_uniform_height_edge {k l : ℕ} (kp : 0<k) (lp : 0<l) :
    ∃ δ C : ℝ,0<δ ∧ 0≤C ∧ ∀{n:ℤ},n≠0 → let R:=max 2 (2*|(n:ℝ)|); ∀{p : ℕ},0<p → ∀(s w z : Bool) {i : ℕ×ℕ},i∈hurwitzHeightSupport p k l n s →
    let x:=(i.1:ℝ)/p;let y:=(i.2:ℝ)/p;let W:=(p:ℝ)*‖hurwitzHeightWeight p k l w z i‖
    (x≤δ → W≤C*x^(-(3/4):ℝ)) ∧ (y≤δ → W≤C*y^(-(3/4):ℝ)) ∧
    (R≤x → W≤C*x^(-(3/2):ℝ)) ∧ (R≤y → W≤C*y^(-(3/2):ℝ)) := by
  obtain ⟨G,g0,H⟩:=hurwitz_signed_profile_derivative (σ:=3/4) (by norm_num) (by norm_num)
  let D:=max (k:ℝ) l
  have dp : 0<D:=(Nat.cast_pos.mpr kp).trans_le (le_max_left ..)
  let δ:=1/(2*D)
  have δp : 0<δ:=by dsimp [δ];positivity
  let γ:ℝ:= -(3/4)
  let C:=G^2*δ^γ
  have e : D*δ=1/2 := by dsimp [δ];field_simp
  refine ⟨δ,C,δp,by dsimp [C];positivity,?_⟩
  intro n nz R
  have nn : 1≤|(n:ℝ)| := by exact_mod_cast (show (1:ℤ)≤|n| from (Int.add_one_le_iff.mpr (abs_pos.mpr nz)))
  intro p pp s w z i hi x y W
  obtain ⟨xp,yp,mag,left,right⟩:=row_bounds pp kp lp s hi
  have val:=weight_bound pp kp lp g0 (fun v _ u=>(H v u).2.1) xp yp w z
  change W≤G^2*(x^γ*y^γ) at val
  have small {u v : ℝ} (h : |(n:ℝ)|≤D*u+D*v) (le:u≤δ) : δ≤v := by
    apply le_of_mul_le_mul_left (a:=D) _ dp
    linarith only [nn,h,mul_le_mul_of_nonneg_left le dp.le,e]
  have big {u v:ℝ} (h:u≤|(n:ℝ)|+D*v) (le:R≤u) : δ*u≤v := by
    apply le_of_mul_le_mul_left (a:=D) _ dp
    rw [←mul_assoc,e];linarith only [h,(le_max_right (2:ℝ) (2*|(n:ℝ)|)).trans le]
  have gneg : γ≤0:=by norm_num [γ]
  have edge {u v:ℝ} (up:0<u) (hyp : W≤G^2*(u^γ*v^γ)) (vn : δ≤v) : W≤C*u^γ := by
    exact hyp.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos δp vn gneg)
      (rpow_nonneg up.le _)) (sq_nonneg _)).trans_eq (by dsimp [C];ring))
  have far {u v:ℝ} (up:0<u) (hyp:W≤G^2*(u^γ*v^γ)) (vn : δ*u≤v) : W≤C*u^(-(3/2):ℝ) := by
    have q:=rpow_le_rpow_of_nonpos (mul_pos δp up) vn gneg
    rw [mul_rpow δp.le up.le] at q
    apply hyp.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q (rpow_nonneg up.le _)) (sq_nonneg _)).trans_eq ?_)
    have pw : u^γ*u^γ=u^(-(3/2):ℝ):=by rw [←rpow_add up];norm_num [γ]
    dsimp only [C];rw [←pw];ring
  have swap : W≤G^2*(y^γ*x^γ):=by simpa only [mul_comm (x^γ)] using val
  exact ⟨fun h=>edge xp val (small mag h),fun h=>edge yp swap (small (by simpa only [add_comm (D*y)] using mag) h),
    fun h=>far xp val (big left h),fun h=>far yp swap (big right h)⟩

end YoungWu
end

-- HeightClip
section
open Finset
namespace YoungWu

noncomputable def hurwitzClippedHeightMass (p k l : ℕ) (n : ℤ) (s w z : Bool) (r R : ℝ) :=
  ∑i∈(hurwitzHeightSupport p k l n s).filter (fun i=>
    i.1∈Ioc ⌊r*p⌋₊ ⌊R*p⌋₊ ∧ i.2∈Ioc ⌊r*p⌋₊ ⌊R*p⌋₊),hurwitzHeightWeight p k l w z i

end YoungWu
end

-- FixedHeightTight
section
open Finset Real
namespace YoungWu

private theorem projected_sum {ι : Type*} [DecidableEq ι] (S:Finset ι) (T:Finset ℕ) (v:ι→ℕ)
    (into:∀i∈S,v i∈T) (inj:Set.InjOn v (S:Set ι)) (f:ℕ→ℝ) (f0:∀h,0≤f h) :
    (∑i∈S,f (v i))≤∑h∈T,f h := by
  rw [←sum_image inj]
  exact sum_le_sum_of_subset_of_nonneg (fun h hh=>by obtain ⟨i,hi,rfl⟩:=mem_image.mp hh;exact into i hi) (fun h _ _=>f0 h)

private theorem is_small {ι : Type*} [DecidableEq ι] {p:ℕ} (pp:0<p) {r C : ℝ} (r0:0≤r) (c0:0≤C)
    (S:Finset ι) (W:ι→ℂ) (v:ι→ℕ) (inj:Set.InjOn v (S:Set ι)) (pos:∀i∈S,0<v i)
    (price:∀i∈S,v i≤⌊r*p⌋₊ → (p:ℝ)*‖W i‖≤C*((v i:ℝ)/p)^(-(3/4):ℝ)) :
    (∑i∈S.filter (fun i=>v i≤⌊r*p⌋₊),‖W i‖)≤4*C*r^(1/4:ℝ) := by
  let A:=S.filter (fun i=>v i≤⌊r*p⌋₊)
  let f (h:ℕ):=((h:ℝ)/p)^(-(3/4):ℝ)
  have pr:=Nat.cast_pos (α:=ℝ).mpr pp
  have q:=projected_sum A (Icc 1 ⌊r*p⌋₊) v (fun i hi=>mem_Icc.mpr ⟨pos i (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
    (inj.mono (filter_subset ..)) f (fun h=>by dsimp [f];positivity)
  calc _≤∑i∈A,(C/p)*f (v i):=by
          apply sum_le_sum;intro i hi
          have e:=price i (mem_filter.mp hi).1 (mem_filter.mp hi).2
          rw [div_mul_eq_mul_div,le_div_iff₀ pr];simpa only [mul_comm (p:ℝ)] using e
       _=(C/p)*(∑i∈A,f (v i)):=by rw [mul_sum]
       _≤(C/p)*(∑h∈Icc 1 ⌊r*p⌋₊,f h):=mul_le_mul_of_nonneg_left q (div_nonneg c0 pr.le)
       _≤_:=by
          rw [div_mul_eq_mul_div,mul_div_assoc]
          exact (mul_le_mul_of_nonneg_left (hurwitz_short_mesh_small pp r0) c0).trans_eq (by ring)

private theorem is_large {ι : Type*} [DecidableEq ι] {p N:ℕ} (pp:0<p) {U C : ℝ} (u2:2≤U) (c0:0≤C)
    (S:Finset ι) (W:ι→ℂ) (v:ι→ℕ) (inj:Set.InjOn v (S:Set ι)) (cap:∀i∈S,v i≤N)
    (price:∀i∈S,⌊U*p⌋₊<v i → (p:ℝ)*‖W i‖≤C*((v i:ℝ)/p)^(-(3/2):ℝ)) :
    (∑i∈S.filter (fun i=>⌊U*p⌋₊<v i),‖W i‖)≤4*C*U^(-(1/2):ℝ) := by
  let A:=S.filter (fun i=>⌊U*p⌋₊<v i)
  let f (h:ℕ):=((h:ℝ)/p)^(-(3/2):ℝ)
  have pr:=Nat.cast_pos (α:=ℝ).mpr pp
  have q:=projected_sum A (Ioc ⌊U*p⌋₊ N) v (fun i hi=>mem_Ioc.mpr ⟨(mem_filter.mp hi).2,cap i (mem_filter.mp hi).1⟩)
    (inj.mono (filter_subset ..)) f (fun h=>by dsimp [f];positivity)
  calc _≤∑i∈A,(C/p)*f (v i):=by
          apply sum_le_sum;intro i hi
          have e:=price i (mem_filter.mp hi).1 (mem_filter.mp hi).2
          rw [div_mul_eq_mul_div,le_div_iff₀ pr];simpa only [mul_comm (p:ℝ)] using e
       _=(C/p)*(∑i∈A,f (v i)):=by rw [mul_sum]
       _≤(C/p)*(∑h∈Ioc ⌊U*p⌋₊ N,f h):=mul_le_mul_of_nonneg_left q (div_nonneg c0 pr.le)
       _≤_:=by
          rw [div_mul_eq_mul_div,mul_div_assoc]
          exact (mul_le_mul_of_nonneg_left (hurwitz_short_mesh_large (N:=N) pp u2) c0).trans_eq (by ring)

theorem hurwitz_uniform_height_clip_error {k l:ℕ} (kp:0<k) (lp:0<l) :
    ∃ δ C : ℝ,0<δ ∧ 0≤C ∧ ∀{n:ℤ},n≠0 → let R:=max 2 (2*|(n:ℝ)|); ∀{r U:ℝ},0<r → r<δ → R<U → ∀{p:ℕ},0<p → ∀s w z:Bool,
    ‖hurwitzHeightMass p k l n s w z-hurwitzClippedHeightMass p k l n s w z r U‖≤
      C*(r^(1/4:ℝ)+U^(-(1/2):ℝ)) := by
  obtain ⟨δ,F,dp,f0,edges⟩:=hurwitz_uniform_height_edge kp lp
  refine ⟨δ,8*F,dp,by positivity,?_⟩
  intro n nz R r U rp rd RU p pp s w z
  have H:=edges nz (p:=p) pp
  have r2 : 2≤R:=le_max_left ..
  let S:=hurwitzHeightSupport p k l n s
  let W:=hurwitzHeightWeight p k l w z
  let A:=⌊r*p⌋₊;let B:=⌊U*p⌋₊
  let good (i:ℕ×ℕ):=i.1∈Ioc A B ∧ i.2∈Ioc A B
  have pr:=Nat.cast_pos (α:=ℝ).mpr pp
  have small {h : ℕ} (e:h≤A) : (h:ℝ)/p≤δ := ((div_le_iff₀ pr).mpr ((Nat.cast_le.mpr e).trans (Nat.floor_le (mul_nonneg rp.le pr.le)))).trans rd.le
  have large {h : ℕ} (e:B<h) : R≤(h:ℝ)/p := (RU.trans ((lt_div_iff₀ pr).mpr (Nat.lt_of_floor_lt e))).le
  have inj:=hurwitz_height_projection_inj (p:=p) kp lp n s
  have bounds (i:ℕ×ℕ) (hi:i∈S) : (0 < i.1 ∧ i.1 ≤ p^2/k) ∧ (0 < i.2 ∧ i.2 ≤ p^2/l) := by
    obtain ⟨m,j⟩:=mem_product.mp (mem_filter.mp hi).1
    have left:=mem_Ioc.mp (mem_filter.mp m).1;have right:=mem_Ioc.mp (mem_filter.mp j).1
    exact ⟨⟨kp.trans left.1,left.2⟩,lp.trans right.1,right.2⟩
  have a:=is_small pp rp.le f0 S W Prod.fst inj.1 (fun i hi=>(bounds i hi).1.1) (fun i hi e=>(H s w z hi).1 (small e))
  have b:=is_small pp rp.le f0 S W Prod.snd inj.2 (fun i hi=>(bounds i hi).2.1) (fun i hi e=>(H s w z hi).2.1 (small e))
  have c:=is_large pp (r2.trans RU.le) f0 S W Prod.fst inj.1 (fun i hi=>(bounds i hi).1.2) (fun i hi e=>(H s w z hi).2.2.1 (large e))
  have d:=is_large pp (r2.trans RU.le) f0 S W Prod.snd inj.2 (fun i hi=>(bounds i hi).2.2) (fun i hi e=>(H s w z hi).2.2.2 (large e))
  classical
  have removed : (∑i∈S,W i)-(∑i∈S.filter good,W i)=∑i∈S.filter (fun i=>¬good i),W i := by
    have q:=sum_filter_add_sum_filter_not S good W;linear_combination -q
  change ‖(∑i∈S,W i)-(∑i∈S.filter good,W i)‖≤_
  rw [removed];apply (norm_sum_le ..).trans
  have total:=add_le_add (add_le_add a b) (add_le_add c d)
  apply le_trans _ (total.trans_eq (by ring))
  simp only [sum_filter,←sum_add_distrib]
  apply sum_le_sum;intro i _
  by_cases h:good i
  · rw [ite_eq_right (not_not.mpr h)];positivity
  · rw [ite_eq_left h]
    simp only [good,mem_Ioc] at h
    split_ifs <;> first | linarith only [norm_nonneg (W i)] | omega

theorem hurwitz_height_clip_error {k l:ℕ} (kp:0<k) (lp:0<l) {n:ℤ} (nz:n≠0) :
    ∃ δ R C : ℝ,0<δ ∧ 2≤R ∧ 0≤C ∧ ∀{r U:ℝ},0<r → r<δ → R<U → ∀{p:ℕ},0<p → ∀s w z:Bool,
    ‖hurwitzHeightMass p k l n s w z-hurwitzClippedHeightMass p k l n s w z r U‖≤
      C*(r^(1/4:ℝ)+U^(-(1/2):ℝ)) := by
  obtain ⟨δ,C,dp,c0,H⟩:=hurwitz_uniform_height_clip_error kp lp
  exact ⟨δ,max 2 (2*|(n:ℝ)|),C,dp,le_max_left ..,c0,H nz⟩

end YoungWu
end

-- HeightSummableBound
section
open Finset Real
open scoped ComplexConjugate
namespace YoungWu


private theorem envelope_sum {c:ℝ} (cp:0<c) :
    ∃ B:ℝ,0≤B ∧ ∀{p:ℕ},0<p → ∀N:ℕ,
    (∑h∈Icc 1 N,hurwitzCompactAreaEnvelope (c*((h:ℝ)/p)))/p≤B := by
  let a:=c^(-(3/4):ℝ)
  let b:=c^(-2:ℝ)
  have a0:0≤a:=rpow_nonneg cp.le _
  have b0:0≤b:=rpow_nonneg cp.le _
  refine ⟨4*a*(2:ℝ)^(1/4:ℝ)+4*b*(2:ℝ)^(-(1/2):ℝ),by positivity,?_⟩
  intro p pp N
  let S:=Icc 1 N
  let f (i:ℕ):=hurwitzCompactAreaEnvelope (c*((i:ℝ)/p))
  let W (i:ℕ):ℂ:=((f i/(p:ℝ):ℝ):ℂ)
  have pr:=Nat.cast_pos (α:=ℝ).mpr pp
  have nrm (i:ℕ):‖W i‖=f i/p := by dsimp only [W];rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (hurwitz_compact_area_envelope_nonneg _) pr.le)]
  have val (i:ℕ) : (p:ℝ)*‖W i‖=f i:=by rw [nrm,mul_div_cancel₀ _ pr.ne']
  have pos (i:ℕ) (hi:i∈S) : 0 < i :=(mem_Icc.mp hi).1
  have e₁:=is_small (r:=(2:ℝ)) pp (by norm_num) a0 S W id Function.injective_id.injOn pos
    (fun i hi _=>by
      have ip:=div_pos (Nat.cast_pos.mpr (pos i hi)) pr
      rw [val];dsimp only [f,hurwitzCompactAreaEnvelope];rw [ite_eq_left (mul_pos cp ip)]
      exact (min_le_left ..).trans_eq (mul_rpow cp.le ip.le))
  have e₂:=is_large (N:=N) (U:=(2:ℝ)) pp (by norm_num) b0 S W id Function.injective_id.injOn (fun i hi=>(mem_Icc.mp hi).2)
    (fun i hi big=>by
      have ip:=div_pos (Nat.cast_pos.mpr (pos i hi)) pr
      have two : 2<(i:ℝ)/p := (lt_div_iff₀ pr).mpr (Nat.lt_of_floor_lt big)
      rw [val];dsimp only [f,hurwitzCompactAreaEnvelope];rw [ite_eq_left (mul_pos cp ip)]
      apply (min_le_right ..).trans;rw [mul_rpow cp.le ip.le]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by linarith only [two]) (by norm_num)) b0)
  have eq:=sum_filter_add_sum_filter_not S (fun i:ℕ=>i≤⌊(2:ℝ)*p⌋₊) (fun i=>‖W i‖)
  simp only [not_le] at eq
  have q:=(add_le_add e₁ e₂);change _≤_ at q
  simp only [id_eq] at q
  rw [eq] at q
  simpa only [nrm,←sum_div] using q

theorem hurwitz_height_absolute_bound {k l:ℕ} (kp:0<k) (lp:0<l) : ∃ C:ℝ,0≤C ∧
    ∀{p:ℕ},0<p → ∀{n:ℤ},n≠0 → ∀s w z:Bool,
    (∑i∈hurwitzHeightSupport p k l n s,‖hurwitzHeightWeight p k l w z i‖)≤C/|(n:ℝ)|^2 := by
  let R:ℝ:=(l:ℝ)/k
  have kr:=Nat.cast_pos (α:=ℝ).mpr kp
  have lr:=Nat.cast_pos (α:=ℝ).mpr lp
  have rp : 0<R:=div_pos lr kr
  let c:=min R R⁻¹
  have cp : 0<c:=lt_min rp (inv_pos.mpr rp)
  obtain ⟨C,c0,H⟩:=hurwitz_compact_chord_majorant cp
  obtain ⟨L,l0,le⟩:=envelope_sum (mul_pos cp lr)
  obtain ⟨K,k0,ke⟩:=envelope_sum (mul_pos cp kr)
  refine ⟨C*(L+K),by positivity,?_⟩
  intro p pp n nz s w z
  have pr:=Nat.cast_pos (α:=ℝ).mpr pp
  have nr:(n:ℝ)≠0:=by exact_mod_cast nz
  let S:=hurwitzHeightSupport p k l n s
  let F (j h:ℕ):=hurwitzCompactAreaEnvelope ((c*j)*((h:ℝ)/p))
  have bound (i:ℕ×ℕ) (hi:i∈S) :
      (p:ℝ)*‖hurwitzHeightWeight p k l w z i‖≤(C/|(n:ℝ)|^2)*(F l i.1+F k i.2) := by
    have zero : 0≤(C/|(n:ℝ)|^2)*(F l i.1+F k i.2) := mul_nonneg (div_nonneg c0 (sq_nonneg _))
      (add_nonneg (hurwitz_compact_area_envelope_nonneg _) (hurwitz_compact_area_envelope_nonneg _))
    by_cases hu:p∣i.1
    · simpa [hurwitzHeightWeight,hurwitzSieveUnitWeight,hu] using zero
    by_cases ju:p∣i.2
    · simpa [hurwitzHeightWeight,hurwitzSieveUnitWeight,ju] using zero
    obtain ⟨m,det⟩:=mem_filter.mp hi
    obtain ⟨a,b⟩:=mem_product.mp m
    have hp:=kp.trans (mem_Ioc.mp (mem_filter.mp a).1).1
    have jp:=lp.trans (mem_Ioc.mp (mem_filter.mp b).1).1
    let u:=(l:ℝ)*i.1/p
    let v:=(k:ℝ)*i.2/p
    have up:0<u:=by dsimp [u];positivity
    have vp:0<v:=by dsimp [v];positivity
    have mag:|(n:ℝ)|≤u+v:=by
      have eq:u+(if s then v else -v)=n:=by
        dsimp only [u,v];unfold hurwitzDeterminantForm hurwitzDetSign at det
        cases s <;> simp only [Bool.false_eq_true,ite_true,ite_false,mul_neg] at det ⊢
        all_goals field_simp;exact_mod_cast det
      cases s <;> simp only [Bool.false_eq_true,ite_true,ite_false] at eq <;> rw [abs_le] <;> constructor <;> linarith only [eq,up,vp]
    have major:=H (min_le_left ..) (min_le_right ..) up vp (abs_pos.mpr nr) mag w z
    have phys:=congrArg norm (hurwitz_layer_grid_weight pp w z ((k,l),i))
    change ‖(p:ℂ)*(hurwitzMellinSignedRayWeight p ((i.1,k),w)*conj (hurwitzMellinSignedRayWeight p ((i.2,l),z)))‖=_ at phys
    rw [norm_mul,Complex.norm_natCast] at phys
    unfold hurwitzHeightWeight;simp only [hurwitzSieveUnitWeight,ite_eq_right hu,ite_eq_right ju]
    rw [phys]
    have r₁ : u/R=(k:ℝ)*i.1/p := by dsimp [u,R];field_simp
    have r₂ : v*R=(l:ℝ)*i.2/p := by dsimp [v,R];field_simp
    change ‖hurwitzNormalizedSignedProfile w _*conj (hurwitzNormalizedSignedProfile z _)‖≤_
    rw [r₁,r₂] at major
    simpa only [F,u,v,mul_div_assoc,mul_assoc] using major
  have inj:=hurwitz_height_projection_inj (p:=p) kp lp n s
  have idx (i:ℕ×ℕ) (hi:i∈S) : i.1∈Icc 1 (p^2/k) ∧ i.2∈Icc 1 (p^2/l) := by
    obtain ⟨a,b⟩:=mem_product.mp (mem_filter.mp hi).1
    have x:=mem_Ioc.mp (mem_filter.mp a).1;have y:=mem_Ioc.mp (mem_filter.mp b).1
    exact ⟨mem_Icc.mpr ⟨kp.trans x.1,x.2⟩,mem_Icc.mpr ⟨lp.trans y.1,y.2⟩⟩
  have left:=projected_sum S _ Prod.fst (fun i hi=>(idx i hi).1) inj.1 (F l) (fun h=>hurwitz_compact_area_envelope_nonneg _)
  have right:=projected_sum S _ Prod.snd (fun i hi=>(idx i hi).2) inj.2 (F k) (fun h=>hurwitz_compact_area_envelope_nonneg _)
  have left' := (div_le_div_of_nonneg_right left pr.le).trans (le pp (p^2/k))
  have right' := (div_le_div_of_nonneg_right right pr.le).trans (ke pp (p^2/l))
  calc _≤∑i∈S,(C/|(n:ℝ)|^2)*(F l i.1+F k i.2)/p:=by
          apply sum_le_sum;intro i hi;apply (le_div_iff₀ pr).mpr;simpa only [mul_comm (p:ℝ)] using bound i hi
       _=(C/|(n:ℝ)|^2)*((∑i∈S,F l i.1)/p+(∑i∈S,F k i.2)/p):=by simp_rw [←sum_div,←mul_sum,sum_add_distrib];ring
       _≤(C/|(n:ℝ)|^2)*(L+K):=mul_le_mul_of_nonneg_left (add_le_add left' right') (div_nonneg c0 (sq_nonneg _))
       _=_:=by ring

theorem hurwitz_height_summable_bound {k l:ℕ} (kp:0<k) (lp:0<l) : ∃ C:ℝ,0≤C ∧
    ∀{p:ℕ},0<p → ∀{n:ℤ},n≠0 → ∀s w z:Bool,
    ‖hurwitzHeightMass p k l n s w z‖≤C/|(n:ℝ)|^2 := by
  obtain ⟨C,c0,H⟩:=hurwitz_height_absolute_bound kp lp
  exact ⟨C,c0,fun pp _ nz s w z=>(norm_sum_le ..).trans (H pp nz s w z)⟩

end YoungWu
end

-- FullShortRow
section
open Finset Real
open scoped ComplexConjugate
namespace YoungWu

noncomputable def hurwitzFullShortRays (p k : ℕ) := (hurwitzForwardRays p).filter (fun u=>u.2=k)

noncomputable def hurwitzFullShortOne (p k : ℕ) (w : Bool) : ℂ :=
  ∑h∈(Ioc k (p^2/k)).filter (fun j=>j.Coprime k),hurwitzSieveUnitWeight p k w h

noncomputable def hurwitzFullShortBox (p k l : ℕ) (w z : Bool) : ℂ :=
  hurwitzDistinctPrimitiveBox p k l (w.xor z) k (p^2/k) l (p^2/l)
    (hurwitzSieveUnitWeight p k w) (fun j=>conj (hurwitzSieveUnitWeight p l z j))

theorem hurwitz_full_short_fiber {p k : ℕ} (kp : 0<k) (uk : ¬p∣k) (F : ℕ×ℕ→ℂ) :
    (∑u∈hurwitzFullShortRays p k,F u)=
      ∑h∈(Ioc k (p^2/k)).filter (fun h=>h.Coprime k ∧ ¬p∣h),F (h,k) := by
  let S:=(Ioc k (p^2/k)).filter (fun h=>h.Coprime k ∧ ¬p∣h)
  have eq : hurwitzFullShortRays p k=S.image (fun h=>(h,k)) := by
    ext ⟨h,j⟩
    have nz (i:ℕ): (i:ZMod p)≠0 ↔ ¬p∣i:=not_congr (ZMod.natCast_eq_zero_iff i p)
    constructor
    · intro hm
      obtain ⟨hh,e⟩:=mem_filter.mp hm
      change j=k at e;subst j
      obtain ⟨hu,kh⟩:=mem_filter.mp hh
      obtain ⟨cs,nu,_⟩:=mem_filter.mp hu
      obtain ⟨_,_,cop,area⟩:=hurwitz_second_rays_iff.mp cs
      exact mem_image.mpr ⟨h,mem_filter.mpr ⟨mem_Ioc.mpr ⟨kh,(Nat.le_div_iff_mul_le kp).mpr area⟩,cop,(nz h).mp nu⟩,rfl⟩
    · intro hm
      obtain ⟨u,hu,eq⟩:=mem_image.mp hm
      obtain ⟨rfl,rfl⟩:=Prod.mk.inj eq
      obtain ⟨sc,cop,un⟩:=mem_filter.mp hu
      have h:=mem_Ioc.mp sc
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hurwitz_second_rays_iff.mpr
        ⟨kp.trans h.1,kp,cop,(Nat.le_div_iff_mul_le kp).mp h.2⟩,(nz u).mpr un,(nz k).mpr uk⟩,h.1⟩,rfl⟩
  rw [eq,sum_image];intro i _ j _ e;exact (Prod.mk.inj e).1

theorem hurwitz_full_short_pair_rows {p k l : ℕ} [Fact p.Prime] (kp:0<k) (lp:0<l) (uk:¬p∣k) (ul:¬p∣l) (w z:Bool) :
    hurwitzDistinctPhysicalDiscrepancy p (hurwitzFullShortRays p k×ˢhurwitzFullShortRays p l) w z
      (hurwitzMellinSignedRayWeight p)=hurwitzFullShortBox p k l w z := by
  rw [hurwitzDistinctPhysicalDiscrepancy,sum_product,hurwitz_full_short_fiber kp uk]
  simp_rw [hurwitz_full_short_fiber lp ul]
  exact hurwitz_masked_interval p k (p^2/k) l (p^2/l) k l w z

theorem hurwitz_full_short_height_split {p k l : ℕ} [Fact p.Prime] (odd:p≠2) (lp:0<l) (ul:¬p∣l) (w z:Bool) :
    hurwitzFullShortBox p k l w z=
    (∑' n:ℤ,if n=0 then 0 else hurwitzHeightMass p k l n (w.xor z) w z)-
    hurwitzFullShortOne p k w*conj (hurwitzFullShortOne p l z)/(p:ℂ) := by
  let X:=p^2/k;let Y:=p^2/l
  let N:=⌈(l:ℝ)*((X:ℝ)/p)+(k:ℝ)*((Y:ℝ)/p)⌉₊
  let s:=w.xor z
  have pp:=(Fact.out:p.Prime).pos
  have pr:=Nat.cast_pos (α:=ℝ).mpr pp
  have cut (u:ℕ) : ⌊((u:ℝ)/p)*p⌋₊=u := by rw [div_mul_cancel₀ _ pr.ne',Nat.floor_natCast]
  have main:=hurwitz_fixed_short_centered_split (p:=p) (k:=k) (a:=(k:ℝ)/p) (b:=(l:ℝ)/p) odd lp ul
    (div_nonneg (Nat.cast_nonneg X) pr.le) (div_nonneg (Nat.cast_nonneg Y) pr.le) w z
  simp only [hurwitzFixedShortCentered,hurwitzFixedShortSingle,hurwitzFixedShortPhysical,cut] at main
  change hurwitzFullShortBox p k l w z=(∑n∈hurwitzCompactLevels N,hurwitzHeightMass p k l n s w z)-_ at main
  rw [main];congr 1
  have support {n:ℤ} (hn:n∉hurwitzCompactLevels N) (nz:n≠0) : hurwitzHeightMass p k l n s w z=0 := by
    apply sum_eq_zero;intro i hi
    exfalso;apply hn;apply mem_erase.mpr;refine ⟨nz,mem_Icc.mpr (abs_le.mp ?_)⟩
    obtain ⟨inbox,det⟩:=mem_filter.mp hi
    obtain ⟨u,v⟩:=mem_product.mp inbox
    have ax:= (mem_Ioc.mp (mem_filter.mp u).1).2
    have ay:= (mem_Ioc.mp (mem_filter.mp v).1).2
    have num := Nat.le_ceil ((l:ℝ)*((X:ℝ)/p)+(k:ℝ)*((Y:ℝ)/p))
    change _≤(N:ℝ) at num
    have bound : (l:ℝ)*i.1+k*i.2≤(p:ℝ)*N := by
      rw [←mul_div_assoc,←mul_div_assoc,←add_div] at num
      rw [mul_comm (p:ℝ)]
      exact (add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ax) (Nat.cast_nonneg l))
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ay) (Nat.cast_nonneg k))).trans ((div_le_iff₀ pr).mp num)
    have v':(l:ℤ)*i.1+k*i.2≤(p:ℤ)*N:=by exact_mod_cast bound
    have d : |hurwitzDeterminantForm k l s i.1 i.2|≤(p:ℤ)*N := by
      apply (abs_add_le ..).trans;cases s <;> simpa [hurwitzDetSign,abs_mul] using v'
    rw [det,abs_mul,abs_of_nonneg (Nat.cast_nonneg p)] at d
    exact le_of_mul_le_mul_left d (Nat.cast_pos.mpr pp)
  rw [tsum_eq_sum (s:=hurwitzCompactLevels N) (fun n hn=>by
    by_cases nz:n=0
    · rw [ite_eq_left nz]
    · rw [ite_eq_right nz];exact support hn nz)]
  exact sum_congr rfl (fun n hn=> (ite_eq_right (mem_erase.mp hn).1).symm)

end YoungWu
end

-- UnitStepQuadrature
section
open Real MeasureTheory Set Filter
open scoped Topology
namespace YoungWu

theorem hurwitz_unit_step_quadrature:∃C:ℝ,0≤C ∧ ∀(f:ℝ→ℂ) {B:ℝ},0≤B→
    IntegrableOn f (Ioi 0)→Summable (fun n:ℕ=>f ((n:ℝ)+1))→
    (∀{x:ℝ},0<x→DifferentiableAt ℝ f x ∧ ‖f x‖≤B*x^(-(1/2):ℝ) ∧ ‖deriv f x‖≤B*x^(-(3/2):ℝ))→
    ‖(∑'n:ℕ,f ((n:ℝ)+1))-∫x in Ioi (0:ℝ),f x‖≤C*B:=by
  let v:=fun n:ℕ=>(if n=0 then (3:ℝ) else 0)+(n:ℝ)^(-(3/2):ℝ)
  have finite:Summable (fun n:ℕ=>if n=0 then (3:ℝ) else 0):=summable_of_ne_finset_zero (s:={0}) (fun n hn=>ite_eq_right (by simpa using hn))
  have vs:Summable v:=finite.add (Real.summable_nat_rpow.mpr (by norm_num))
  have v0 (n:ℕ):0≤v n:=by dsimp only [v];split <;> positivity
  let C:=∑'n:ℕ,v n
  refine ⟨C,tsum_nonneg v0,?_⟩
  intro f B b0 fi fs bound
  let I:=fun n:ℕ=>∫x in (n:ℝ)..((n:ℝ)+1),f x
  have ii (n:ℕ):IntervalIntegrable f volume (n:ℝ) ((n:ℝ)+1):=by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
    exact fi.mono_set (fun x h=>(Nat.cast_nonneg n).trans_lt h.1)
  have step (n:ℕ):‖f ((n:ℝ)+1)-I n‖≤B*v n:=by
    rcases Nat.eq_zero_or_pos n with rfl|np
    · have b:= (bound (x:=1) zero_lt_one).2.1
      have cap:‖∫x in Ioc (0:ℝ) 1,f x‖≤2*B:=by
        have p:IntegrableOn (fun x:ℝ=>x^(-(1/2):ℝ)) (Ioc 0 1):=(intervalIntegral.intervalIntegrable_rpow' (by norm_num:(-1:ℝ)< -(1/2:ℝ))).1
        have q:=norm_integral_le_of_norm_le (p.const_mul B) ((ae_restrict_mem (μ:=volume) measurableSet_Ioc).mono (fun x hx=>(bound hx.1).2.1))
        rw [MeasureTheory.integral_const_mul,←intervalIntegral.integral_of_le (f:=fun x:ℝ=>x^(-(1/2):ℝ)) zero_le_one,integral_rpow (Or.inl (by norm_num:(-1:ℝ)< -(1/2:ℝ)))] at q
        norm_num at q;linarith
      simp only [Real.one_rpow,mul_one] at b
      simp only [v,I,Nat.cast_zero,zero_add,ite_true,Real.zero_rpow (by norm_num:-(3/2:ℝ)≠0),add_zero,intervalIntegral.integral_of_le zero_le_one]
      exact (norm_sub_le ..).trans (by linarith)
    · let a:ℝ:=n
      have ap:0<a:=Nat.cast_pos.mpr np
      let D:=B*a^(-(3/2):ℝ)
      have d0:0≤D:=mul_nonneg b0 (Real.rpow_nonneg ap.le _)
      have osc {x:ℝ} (hx:x∈Ioc a (a+1)):‖f (a+1)-f x‖≤D:=by
        have pos:=ap.trans hx.1
        have dr (u:ℝ) (hu:u∈Icc x (a+1)):‖deriv f u‖≤D:=(bound (pos.trans_le hu.1)).2.2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ap (hx.1.le.trans hu.1) (by norm_num)) b0)
        have mv:=norm_image_sub_le_of_norm_deriv_le_segment' (f:=f) (a:=x) (b:=a+1) (f':=deriv f) (fun u hu=>(bound (pos.trans_le hu.1)).1.hasDerivAt.hasDerivWithinAt) (fun u hu=>dr u ⟨hu.1,hu.2.le⟩) (a+1) ⟨hx.2,le_rfl⟩
        apply mv.trans
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (show a+1-x≤1 by linarith only [hx.1]) d0
      have e:(∫x in a..a+1,f (a+1)-f x)=f (a+1)-I n:=by
        rw [intervalIntegral.integral_sub intervalIntegrable_const (ii n),intervalIntegral.integral_const]
        simp only [add_sub_cancel_left,one_smul];rfl
      have q:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=a+1) (f:=fun x=>f (a+1)-f x) (C:=D) (fun x hx=>osc (by simpa only [uIoc_of_le (by linarith:a≤a+1)] using hx))
      rw [e,add_sub_cancel_left,abs_one,mul_one] at q
      simpa only [v,ite_eq_right np.ne',zero_add,a,D] using q
  let A (n:ℕ):=Ioc (0:ℝ) (n:ℝ)
  have un:(⋃n:ℕ,A n)=Ioi 0:=by
    ext x;constructor
    · rintro ⟨_,⟨n,rfl⟩,hx⟩;exact hx.1
    · intro hx;obtain ⟨n,hn⟩:=exists_nat_ge x;exact mem_iUnion.mpr ⟨n,hx,hn⟩
  have cv:=tendsto_setIntegral_of_monotone (f:=f) (s:=A) (fun _=>measurableSet_Ioc) (fun n m le=>Ioc_subset_Ioc_right (Nat.cast_le.mpr le)) (un.symm ▸ fi)
  rw [un] at cv
  apply le_of_tendsto ((fs.hasSum.tendsto_sum_nat.sub cv).norm)
  apply Filter.Eventually.of_forall;intro N
  have glue:=intervalIntegral.sum_integral_adjacent_intervals (a:=fun n:ℕ=>(n:ℝ)) (n:=N) (fun n _=>by simpa only [Nat.cast_add,Nat.cast_one] using ii n)
  change ‖(∑n∈Finset.range N,f ((n:ℝ)+1))-(∫x in Ioc (0:ℝ) N,f x)‖≤_
  simp only [Nat.cast_zero,Nat.cast_add,Nat.cast_one] at glue
  rw [←intervalIntegral.integral_of_le (Nat.cast_nonneg N),←glue,←Finset.sum_sub_distrib]
  apply (norm_sum_le ..).trans
  apply (Finset.sum_le_sum (fun n _=>step n)).trans
  rw [←Finset.mul_sum,mul_comm C B]
  exact mul_le_mul_of_nonneg_left (vs.sum_le_tsum _ (fun n _=>v0 n)) b0

end YoungWu
end

-- HeckeTrueOverlapProfile
section
open Set Real MeasureTheory Matrix
open scoped MatrixGroups ContDiff YoungWu.HurwitzOrbit
namespace YoungWu
open private coordinates coord_smooth overlap_integrand zcut from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part040RealAngularCut

private theorem overlap_z_support {α β η:ℝ} (ap:0<α) (bp:0<β) (ep:0<η)
    (small:η≤1/136) (ab:α*β≤η) {g:SL(2,ℝ)} (nz:hurwitzRealOverlap α β η g≠0) :
    |g 1 1-1|≤16*η := by
  let B:=hurwitzRealBump α β η
  have eh:η≤1/2 := by linarith
  have ex : ∃u:SL(2,ℝ), B (g*u)*B u≠0 := by
    by_contra! no
    apply nz
    rw [hurwitz_overlap_integral_eq _ _ _ _ (hurwitz_real_bump_nonneg ap bp ep eh ab)]
    change (∫u:SL(2,ℝ),B (g*u)*B u ∂hurwitzProbabilityHaar)=0
    simp_rw [no,integral_zero]
  obtain ⟨u,hu⟩:=ex
  have window (v:SL(2,ℝ)) (h:B v≠0) : HurwitzHeckeEntryWindow α β (4*η) v := by
    obtain ⟨a,b,c,d⟩:=hurwitz_real_bump_support ap bp ep eh ab h
    exact ⟨a,b,c,by linarith⟩
  have h:= (hurwitz_hecke_relative_window (by linarith : 4*η≤1) (by linarith : α*β≤4*η)
    (window _ (left_ne_zero_of_mul hu)) (window _ (right_ne_zero_of_mul hu))).botRight
  rw [mul_inv_cancel_right] at h
  linarith

private theorem body (α β η x y z:ℝ) (ap:0<α) (bp:0<β) (ep:0<η) (small:η≤1/136)
    (ab:α*β≤η) (z0:|z|≤17) :
    let a : HurwitzHeckeOverlapPoint := (((α*β,α*β/η,η),x,y),z)
    let A:=hurwitzMatrixChart (β*y,1+η*z) (α*x)
    hurwitzRealOverlap α β η A = ((π^2/6)/(α*β*η)) *
      (∫ w in hurwitzHeckeBumpCube, overlap_integrand hurwitzHeckeTensorCut (a,w)) := by
  intro a A
  let M := (π^2/6)/(α*β*η)
  let H:=fun w:HurwitzChartTriple => overlap_integrand hurwitzHeckeTensorCut (a,w)
  have eh:η≤1/2 := by linarith
  have hs (t:ℝ) (ht:|t|≤17) : |(1+η*t)-1|≤1/8 := by
    rw [add_sub_cancel_left,abs_mul,abs_of_pos ep]
    nlinarith only [mul_le_mul_of_nonneg_left ht ep.le,small]
  have nd (t:ℝ) (ht:|t|≤17) : 1+η*t≠0 := by
    have q:=(abs_le.mp (hs t ht)).1;linarith
  have cont : Continuous H := by
    have hc:=coord_smooth.continuous
    have fc:=hurwitz_hecke_tensor_smooth.continuous
    dsimp only [H,overlap_integrand];fun_prop
  have out (w:HurwitzChartTriple) (bad:w∉hurwitzHeckeBumpCube) : H w=0 := by
    simp only [H,overlap_integrand,hurwitz_hecke_tensor_support _ bad,mul_zero]
  have ih : Integrable H (volume.prod (volume.prod volume)) := by
    apply cont.integrable_of_hasCompactSupport
    exact HasCompactSupport.intro' (isCompact_Icc (a:=((-1,-1,-1):HurwitzChartTriple)) (b:=(1,1,1))) isClosed_Icc out
  have F := hurwitz_real_bump_continuous α β η
  have integ : Integrable (fun g : SL(2,ℝ) => hurwitzRealBump α β η (A*g)*hurwitzRealBump α β η g) hurwitzProbabilityHaar := by
    have c : Continuous (fun g : SL(2,ℝ) => hurwitzRealBump α β η (A*g)*hurwitzRealBump α β η g) := (F.comp ((continuous_const (y:=A)).mul continuous_id)).mul F
    have s := (hurwitz_real_bump_compact ap bp ep eh ab).mul_left (f:=fun g:SL(2,ℝ)=>hurwitzRealBump α β η (A*g))
    exact (c.integrable_of_hasCompactSupport (μ:=hurwitzRealHaar) s).smul_measure ENNReal.ofReal_ne_top
  rw [hurwitz_overlap_integral_eq _ _ _ _ (hurwitz_real_bump_nonneg ap bp ep eh ab),
    hurwitz_hecke_bump_expectation (fun g => hurwitzRealBump α β η (A*g)) ap bp ep eh ab integ]
  have point (X Y Z:ℝ) : hurwitzRealBump α β η (A*hurwitzMatrixChart (β*Y,1+η*Z) (α*X))*
      hurwitzHeckeTensorCut (X,Y,Z) = M*H (X,Y,Z) := by
    let w:HurwitzChartTriple := (X,Y,Z)
    by_cases hw:w∈hurwitzHeckeBumpCube
    · have hz17 : |Z|≤17 := (abs_le.mpr ⟨hw.1.2.2,hw.2.2.2⟩ : |Z|≤1).trans (by norm_num)
      let B:=hurwitzMatrixChart (β*Y,1+η*Z) (α*X)
      let v:=hurwitzHeckeReadChart α β η (A*B)
      have coord : v = coordinates (a,w) := by
        have raw := hurwitz_hecke_scaled_chart_product ap.ne' bp.ne' ep.ne' x y z X Y Z (nd z z0) (nd Z hz17)
        dsimp only [v,A,B]
        rw [hurwitz_matrix_chart_basic _ _ _ (nd z z0),hurwitz_matrix_chart_basic _ _ _ (nd Z hz17),raw]
        dsimp only [coordinates,a,w,hurwitzHeckeScaledProduct]
        rw [hurwitz_hecke_local_modulus_eq (hs z z0),hurwitz_hecke_local_modulus_eq (hs Z hz17)]
        simp only [div_eq_mul_inv]
      have d0 : (A*B) 1 1 = 1+η*v.2.2 := by
        change (A*B) 1 1=1+η*(((A*B) 1 1-1)/η);field_simp;ring
      have core : hurwitzRealBump α β η (A*B)=M*((A*B) 1 1)*hurwitzHeckeTensorCut v := by
        dsimp only [hurwitzRealBump,hurwitzHeckeChartBump,v,hurwitzHeckeReadChart,hurwitzHeckeTensorCut,M]
        ring
      change hurwitzRealBump α β η (A*B)*hurwitzHeckeTensorCut w=_
      rw [core,d0,coord]
      dsimp only [H,overlap_integrand,a,w,M]
      ring
    · change _*hurwitzHeckeTensorCut w=M*H w
      rw [hurwitz_hecke_tensor_support _ hw,out _ hw,mul_zero,mul_zero]
  simp_rw [point,integral_const_mul]
  change M*_ = M*(∫ w in hurwitzHeckeBumpCube,H w)
  congr 1
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero out]
  change _=∫w:HurwitzChartTriple,H w ∂volume.prod (volume.prod volume)
  rw [integral_prod_symm H ih,integral_prod_symm _ ih.integral_prod_right]

theorem hurwitz_hecke_true_overlap_profile {α β η:ℝ} (ap:0<α) (bp:0<β) (ep:0<η)
    (small:η≤1/136) (ab:α*β≤η) (x y z:ℝ) (dp:0<1+η*z) :
    (hurwitzRealOverlap α β η (hurwitzMatrixChart (β*y,1+η*z) (α*x)):ℂ)=
      (((π^2/6)/(α*β*η):ℝ):ℂ)*hurwitzHeckeOverlapProfile hurwitzHeckeTensorCut (((α*β,α*β/η,η),x,y),z) := by
  let A:=hurwitzMatrixChart (β*y,1+η*z) (α*x)
  have outside (bad:16 < |z|) : hurwitzRealOverlap α β η A=0 := by
    by_contra nz
    have h:=overlap_z_support ap bp ep small ab nz
    have d : A 1 1 = 1+η*z := by dsimp only [A];rw [hurwitz_matrix_chart_basic _ _ _ dp.ne'];rfl
    rw [d,add_sub_cancel_left,abs_mul,abs_of_pos ep] at h
    nlinarith [mul_pos ep (sub_pos.mpr bad)]
  by_cases h:|z|≤17
  · have eqn:=body α β η x y z ap bp ep small ab h
    change hurwitzRealOverlap α β η A=_ at eqn
    have factored : (((π^2/6)/(α*β*η):ℝ):ℂ)*hurwitzHeckeOverlapProfile hurwitzHeckeTensorCut (((α*β,α*β/η,η),x,y),z)=
        ((zcut z*hurwitzRealOverlap α β η A:ℝ):ℂ) := by
      rw [eqn];unfold hurwitzHeckeOverlapProfile;push_cast;ring
    rw [factored]
    by_cases smallZ:|z|≤16
    · have one : zcut z=1 := zcut.one_of_mem_closedBall (by simpa [Metric.mem_closedBall,Real.dist_eq,zcut] using smallZ)
      rw [one,one_mul]
    · rw [outside (lt_of_not_ge smallZ),mul_zero]
  · have van:=hurwitz_hecke_overlap_profile_support hurwitzHeckeTensorCut ((α*β,α*β/η,η),x,y) z (fun t=>h (abs_le.mpr t))
    change (hurwitzRealOverlap α β η A:ℂ)=_
    rw [van,outside (by linarith [lt_of_not_ge h]),mul_zero,Complex.ofReal_zero]

end YoungWu
end

-- HeckeZeroProfile
section
open Real Set MeasureTheory Metric
open scoped ContDiff Classical
namespace YoungWu
noncomputable abbrev hurwitzZeroP := hurwitzHeckeOverlapProfile hurwitzHeckeTensorCut
noncomputable def hurwitzZeroQ (v:HurwitzHeckeOverlapPoint):ℂ:=
  ((hurwitzHeckeLocalModulus (1+v.1.1.2.2*v.2))⁻¹:ℝ) • hurwitzZeroP v

theorem hurwitz_zero_Q_smooth:ContDiff ℝ ∞ hurwitzZeroQ:=by
  have d:ContDiff ℝ ∞ (fun v:HurwitzHeckeOverlapPoint=>1+v.1.1.2.2*v.2):=by fun_prop
  exact ((hurwitz_hecke_local_modulus_smooth.comp d).inv (fun _=>(hurwitz_hecke_local_modulus_pos _).ne')).smul
    (hurwitz_hecke_overlap_profile_smooth _ hurwitz_hecke_tensor_smooth)

theorem hurwitz_zero_Q_support (a:HurwitzHeckeOverlapParams) (z:ℝ) (h:z∉Icc (-17:ℝ) 17):hurwitzZeroQ (a,z)=0:=by
  simp [hurwitzZeroQ,hurwitzZeroP,hurwitz_hecke_overlap_profile_support _ a z h]

theorem hurwitz_zero_Q_density (θ ρ η x y z:ℝ) (ep:0≤η) (eh:η≤1/136):
    (1+η*z) • hurwitzZeroQ (((θ,ρ,η),x,y),z)=hurwitzZeroP (((θ,ρ,η),x,y),z):=by
  by_cases h:z∈Icc (-17:ℝ) 17
  · have k:|(1+η*z)-1|≤1/8:=by
      rw [add_sub_cancel_left,abs_mul,abs_of_nonneg ep]
      nlinarith only [mul_le_mul_of_nonneg_left (abs_le.mpr h) ep,eh]
    have ne:(1+η*z)≠0:= (hurwitz_hecke_local_modulus_eq k ▸ hurwitz_hecke_local_modulus_pos (1+η*z)).ne'
    simp only [hurwitzZeroQ,hurwitz_hecke_local_modulus_eq k,smul_smul,mul_inv_cancel₀ ne,one_smul]
  · rw [hurwitz_zero_Q_support _ _ h,smul_zero,hurwitzZeroP,hurwitz_hecke_overlap_profile_support _ _ _ h]

theorem hurwitz_zero_profile_bounds:
    ∃C:ℝ,0≤C ∧
    (∀a:HurwitzHeckeOverlapParams,‖a‖≤20→∀z:ℝ,‖hurwitzZeroQ (a,z)‖≤C) ∧
    (∀a:HurwitzHeckeOverlapParams,‖a‖≤20→∀η:ℝ,0<η→
      (∫d:ℝ,‖deriv (fun t:ℝ=>hurwitzZeroQ (a,(t-1)/η)) d‖)≤C) ∧
    (∀v w:HurwitzHeckeOverlapPoint,‖v‖≤20→‖w‖≤20→‖hurwitzZeroP v-hurwitzZeroP w‖≤C*‖v-w‖):=by
  let K:=closedBall (0:HurwitzHeckeOverlapParams) 20
  let S:=closedBall (0:HurwitzHeckeOverlapPoint) 20
  have ks:IsCompact K:=isCompact_closedBall ..
  have ss:IsCompact S:=isCompact_closedBall ..
  obtain ⟨A,va⟩:= (ks.prod (isCompact_Icc (a:=(-17:ℝ)) (b:=17))).exists_bound_of_continuousOn hurwitz_zero_Q_smooth.continuous.continuousOn
  obtain ⟨B,b0,vb⟩:=hurwitz_hecke_parameter_profile K ks _ hurwitz_zero_Q_smooth (fun a _=>hurwitz_zero_Q_support a) 1
  have smooth:=hurwitz_hecke_overlap_profile_smooth _ hurwitz_hecke_tensor_smooth
  obtain ⟨D,vd⟩:=ss.exists_bound_of_continuousOn (smooth.continuous_fderiv (by simp)).continuousOn
  let C:=max (max A B) D
  have bc:B≤C:=(le_max_right ..).trans (le_max_left ..)
  refine ⟨C,b0.trans bc,?_,?_,?_⟩
  · intro a ha z
    by_cases h:z∈Icc (-17:ℝ) 17
    · exact (va (a,z) ⟨by simpa [K,mem_closedBall,dist_zero_right] using ha,h⟩).trans ((le_max_left A B).trans (le_max_left ..))
    · rw [hurwitz_zero_Q_support _ _ h,norm_zero];exact b0.trans bc
  · intro a ha η ep
    have hf:ContDiff ℝ ∞ (fun z:ℝ=>hurwitzZeroQ (a,z)):=hurwitz_zero_Q_smooth.comp (contDiff_const.prodMk contDiff_id)
    have h:=hurwitz_hecke_centered_derivative_cost 1 _ hf ep
    simp only [iteratedDeriv_one,pow_one,mul_inv_cancel₀ ep.ne',one_mul] at h
    rw [h]
    simpa only [iteratedDeriv_one] using (vb a (by simpa [K,mem_closedBall,dist_zero_right] using ha)).trans bc
  · intro v w hv hw
    apply ((convex_closedBall (0:HurwitzHeckeOverlapPoint) 20).norm_image_sub_le_of_norm_fderiv_le
      (fun _ _=>smooth.differentiable (by simp) _) vd (by simpa [S,mem_closedBall,dist_zero_right] using hw) (by simpa [S,mem_closedBall,dist_zero_right] using hv)).trans
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)
end YoungWu
end

-- HeckeZeroVariation
section
open Real Set MeasureTheory Finset
open scoped ContDiff Classical
namespace YoungWu

noncomputable def hurwitzZeroCombination {ι:Type*} (S:Finset ι) (a:ι→HurwitzHeckeOverlapParams) (m η t:ℝ):ℂ:=
  (m:ℂ)*∑i∈S,hurwitzZeroQ (a i,(t-1)/η)

theorem hurwitz_zero_variation:
    ∃C:ℝ,0≤C ∧ ∀{ι:Type*}(S:Finset ι)(a:ι→HurwitzHeckeOverlapParams),
      (∀i∈S,‖a i‖≤20)→∀ {m η : ℝ}, 0 ≤ m → 0 < η →
      (let f:=hurwitzZeroCombination S a m η
      ContDiff ℝ ∞ f ∧ (∀t:ℝ,‖f t‖≤ m*S.card*C) ∧
      (∀R:ℝ, (∫t in Set.Ioc 0 R,‖deriv f t‖)≤ m*S.card*C)):=by
  obtain ⟨C,c0,W,V,_⟩:=hurwitz_zero_profile_bounds
  refine ⟨C,c0,?_⟩
  intro ι S a ar m η mp ep f
  let g:=fun i:ι=>fun t:ℝ=>hurwitzZeroQ (a i,(t-1)/η)
  have gd(i:ι):ContDiff ℝ ∞ (g i):=hurwitz_zero_Q_smooth.comp (by fun_prop)
  have gs:ContDiff ℝ ∞ (fun t:ℝ=>∑i∈S,g i t):=by fun_prop (disch:=intros;exact gd _)
  have eq:f=fun t:ℝ=>(m:ℂ)*∑i∈S,g i t:=rfl
  have mc:‖(m:ℂ)‖=m:=by rw [Complex.norm_real,Real.norm_of_nonneg mp]
  refine ⟨eq ▸ contDiff_const.mul gs,?_,?_⟩
  · intro t
    rw [eq,norm_mul,mc,mul_assoc];apply mul_le_mul_of_nonneg_left _ mp
    apply (norm_sum_le ..).trans
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (fun i h=>W (a i) (ar i h) ((t-1)/η))
  · intro R
    let I:=Set.Ioc (0:ℝ) R
    have gi (i:ι):Integrable (fun t:ℝ=>‖deriv (g i) t‖):=by
      have cs:HasCompactSupport (g i):=by
        apply HasCompactSupport.intro' (isCompact_Icc (a:=1-17*η) (b:=1+17*η)) isClosed_Icc
        intro t ht;apply hurwitz_zero_Q_support;intro h
        exact ht ⟨by linarith only [(le_div_iff₀ ep).mp h.1],by linarith only [(div_le_iff₀ ep).mp h.2]⟩
      exact (((gd i).continuous_deriv (by simp)).integrable_of_hasCompactSupport cs.deriv).norm
    have d (t:ℝ):deriv f t=(m:ℂ)*∑i∈S,deriv (g i) t:=by
      rw [eq,deriv_const_mul _ (gs.differentiable (by simp) t),deriv_fun_sum (fun i _=>(gd i).differentiable (by simp) t)]
    have sm:Integrable (fun t:ℝ=>∑i∈S,‖deriv (g i) t‖) (volume.restrict I):=integrable_finsetSum _ fun i _=>(gi i).integrableOn
    have large (i:ι) (h:i∈S):(∫t in I,‖deriv (g i) t‖)≤C:=
      (setIntegral_le_integral (gi i) (Filter.Eventually.of_forall (fun _=>norm_nonneg _))).trans (V (a i) (ar i h) η ep)
    simp_rw [d,norm_mul,mc,integral_const_mul]
    rw [mul_assoc];apply mul_le_mul_of_nonneg_left _ mp
    have sd:Integrable (fun t:ℝ=>∑i∈S,deriv (g i) t) (volume.restrict I):=integrable_finsetSum _ (fun i _=>(integrable_norm_iff ((gd i).continuous_deriv (by simp)).aestronglyMeasurable).mp (gi i).integrableOn)
    calc
      _≤∫t in I,∑i∈S,‖deriv (g i) t‖:=integral_mono sd.norm sm (fun _=>norm_sum_le ..)
      _=∑i∈S,∫t in I,‖deriv (g i) t‖:=integral_finsetSum _ (fun i _=>(gi i).integrableOn)
      _≤_:=by simpa only [sum_const,nsmul_eq_mul] using sum_le_sum large

end YoungWu
end

-- HeckeZeroChart
section
open Real Matrix Set MeasureTheory
open scoped ContDiff Classical MatrixGroups
namespace YoungWu

noncomputable def hurwitzZeroField (α β η d c b:ℝ):ℂ:=
  (((π^2/6)/(α*β*η):ℝ):ℂ)*hurwitzZeroP (((α*β,α*β/η,η),b/α,c/β),(d-1)/η)

theorem hurwitz_zero_field_actual {α β η:ℝ} (ap:0<α) (bp:0<β) (ep:0<η)
    (eh:η≤1/136) (ab:α*β≤η) (d c b:ℝ) (dp:0<d):
    hurwitzZeroField α β η d c b=(hurwitzRealOverlap α β η (hurwitzMatrixChart (c,d) b):ℂ):=by
  have e:1+η*((d-1)/η)=d:=by field_simp;ring
  have k:=hurwitz_hecke_true_overlap_profile ap bp ep eh ab (b/α) (c/β) ((d-1)/η) (by rwa [e])
  rw [e,show α*(b/α)=b by field_simp,show β*(c/β)=c by field_simp] at k
  exact k.symm

theorem hurwitz_zero_field_outside {α β η:ℝ} (ep:0<η) (d:ℝ)
    (out:d∉Ioc (1-18*η) (1+18*η)) (c b:ℝ):hurwitzZeroField α β η d c b=0:=by
  have h:(d-1)/η ∉ Icc (-17:ℝ) 17:=by
    intro t;apply out
    exact ⟨by linarith only [(le_div_iff₀ ep).mp t.1,ep],by linarith only [(div_le_iff₀ ep).mp t.2,ep]⟩
  simp [hurwitzZeroField,hurwitzZeroP,hurwitz_hecke_overlap_profile_support _ _ _ h]

theorem hurwitz_zero_params_norm {α β η b c:ℝ} (ap:0<α) (bp:0<β) (ep:0<η)
    (eh:η≤1) (ab:α*β≤η) (xb:|b|≤5) (yc:|c|≤5):
    ‖(((α*β,α*β/η,η),b,c):HurwitzHeckeOverlapParams)‖≤20:=by
  simp only [Prod.norm_mk,Real.norm_eq_abs,max_le_iff,abs_of_pos (mul_pos ap bp),abs_of_pos (div_pos (mul_pos ap bp) ep),abs_of_pos ep]
  exact ⟨⟨by linarith,by linarith only [(div_le_one ep).mpr ab],by linarith⟩,by linarith,by linarith⟩

theorem hurwitz_zero_field_lip:
    ∃C:ℝ,0≤C ∧ ∀{α β η:ℝ},0<α→0<β→0<η→η≤1/136→α*β≤η→
      ∀(p K L:ℕ),0<p→(K:ℝ)/p≤5*α→(L:ℝ)/p≤5*β→∀d∈Ioc (1-18*η) (1+18*η),
      ∀x∈Icc (1:ℝ) 2,∀y∈Icc (1:ℝ) 2,∀u∈Icc (1:ℝ) 2,∀v∈Icc (1:ℝ) 2,
      ‖hurwitzZeroField α β η d ((2*x-3)*L/p) ((2*y-3)*K/p)-
        hurwitzZeroField α β η d ((2*u-3)*L/p) ((2*v-3)*K/p)‖≤C/(α*β*η)*(|x-u|+|y-v|):=by
  obtain ⟨B,b0,_,_,W⟩:=hurwitz_zero_profile_bounds
  refine ⟨(π^2/6)*B*10,by positivity,?_⟩
  intro α β η ap bp ep eh ab p K L pp kb lc d hd x hx y hy u hu v hv
  let n (t A r:ℝ):=(2*t-3)*A/p/r
  let z:=(d-1)/η
  let s (x y:ℝ):HurwitzHeckeOverlapPoint:=(((α*β,α*β/η,η),n y K α,n x L β),z)
  have pr:0<(p:ℝ):=by exact_mod_cast pp
  have zn:|z|≤18:=abs_le.mpr ⟨(le_div_iff₀ ep).mpr (by linarith only [hd.1]),(div_le_iff₀ ep).mpr (by linarith only [hd.2])⟩
  have sc {A r:ℝ} (h:0≤A) (r0:0<r) (b:A/p≤5*r):|A/p/r|≤5:=by
    rw [abs_of_nonneg (by positivity)];exact (div_le_iff₀ r0).mpr (by linarith)
  have nm {t A r:ℝ} (ht:t∈Icc (1:ℝ) 2) (h:0≤A) (r0:0<r) (b:A/p≤5*r):|n t A r|≤5:=by
    have le:|2*t-3|≤1:=abs_le.mpr ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
    rw [show n t A r=(2*t-3)*(A/p/r) by dsimp only [n];ring,abs_mul]
    simpa using mul_le_mul le (sc h r0 b) (abs_nonneg _) zero_le_one
  have sn {t v:ℝ} (ht:t∈Icc 1 2) (hv:v∈Icc 1 2):‖s t v‖≤20:=by
    apply max_le (hurwitz_zero_params_norm ap bp ep (by linarith) ab (nm hv (Nat.cast_nonneg _) ap kb) (nm ht (Nat.cast_nonneg _) bp lc)) (zn.trans (by norm_num))
  have dn {t u A r:ℝ} (h:0≤A) (r0:0<r) (b:A/p≤5*r):|n t A r-n u A r|≤10*|t-u|:=by
    rw [show n t A r-n u A r=(2*(A/p/r))*(t-u) by dsimp only [n];ring,abs_mul,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_right (by linarith only [sc h r0 b]) (abs_nonneg _)
  have dist:‖s x y-s u v‖≤10*(|x-u|+|y-v|):=by
    simp only [s,Prod.mk_sub_mk,sub_self,Prod.norm_mk,norm_zero,Real.norm_eq_abs,max_le_iff]
    have xx:=dn (t:=x) (u:=u) (Nat.cast_nonneg _) bp lc
    have yy:=dn (t:=y) (u:=v) (Nat.cast_nonneg _) ap kb
    constructor
    · constructor
      · positivity
      · exact ⟨by linarith only [yy,abs_nonneg (x-u)],by linarith only [xx,abs_nonneg (y-v)]⟩
    · positivity
  let m:ℝ:=(π^2/6)/(α*β*η)
  change ‖(m:ℂ)*hurwitzZeroP (s x y)-(m:ℂ)*hurwitzZeroP (s u v)‖≤_
  rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by dsimp [m];positivity)]
  apply (mul_le_mul_of_nonneg_left ((W _ _ (sn hx hy) (sn hu hv)).trans (mul_le_mul_of_nonneg_left dist b0)) (by dsimp [m];positivity)).trans_eq
  dsimp only [m];ring
end YoungWu
end

-- HeckeOverlapHaarBox
section
open Real Matrix Set MeasureTheory
open scoped Classical MatrixGroups ENNReal Interval YoungWu.HurwitzOrbit
namespace YoungWu

private theorem signed_chart_box {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F:SL(2,ℝ)→E) (hi:Integrable F hurwitzProbabilityHaar) {B C R:ℝ}
    (bounds:∀g:SL(2,ℝ),F g≠0→|g 0 1|<B ∧ |g 1 0|<C ∧ 0<g 1 1 ∧ g 1 1≤R):
    (∫g,F g ∂hurwitzProbabilityHaar)=(6/π^2:ℝ) •
      (∫d:ℝ in Ioc 0 R,d⁻¹ • (∫c in -C..C,∫b in -B..B,F (hurwitzMatrixChart (c,d) b))):=by
  have away (g:SL(2,ℝ)) (hd:g 1 1≤0):F g=0:=by by_contra h;exact (not_lt_of_ge hd) (bounds g h).2.2.1
  rw [hurwitz_probability_chart F hi away]
  apply congrArg (fun e:E=>(6/π^2:ℝ) • e)
  let h:=fun d:ℝ=>∫c:ℝ,d⁻¹ • (∫b:ℝ,F (hurwitzMatrixChart (c,d) b))
  have ch (c b d:ℝ) (hd:0<d) (nz:F (hurwitzMatrixChart (c,d) b)≠0):|b|<B ∧ |c|<C ∧ d≤R:=by
    have z:=bounds _ nz;rw [hurwitz_matrix_chart_basic b c d hd.ne'] at z
    exact ⟨z.1,z.2.1,z.2.2.2⟩
  have cutoff:∀d∈Ioi (0:ℝ),d∉Ioc 0 R→h d=0:=by
    intro d hd no
    have none (c b:ℝ):F (hurwitzMatrixChart (c,d) b)=0:=by by_contra ng;exact no ⟨hd,(ch c b d hd ng).2.2⟩
    simp [h,none]
  change (∫d in Ioi (0:ℝ),h d)=_
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (s:=Ioc 0 R) (t:=Ioi 0) (f:=h) measurableSet_Ioi.nullMeasurableSet (fun _ hd=>hd.1) (Filter.Eventually.of_forall (fun d hd=>cutoff d hd.1 hd.2))]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro d hd
  have db:∀c:ℝ,(∫b:ℝ,F (hurwitzMatrixChart (c,d) b))=∫b in -B..B,F (hurwitzMatrixChart (c,d) b):=by
    intro c
    by_cases be:0≤B
    · rw [intervalIntegral.integral_of_le (by linarith),setIntegral_eq_integral_of_forall_compl_eq_zero (fun b out=>by
        by_contra ng;have z:=abs_lt.mp (ch c b d hd.1 ng).1;exact out ⟨z.1,z.2.le⟩)]
    · have van (b:ℝ):F (hurwitzMatrixChart (c,d) b)=0:=by
        by_contra ng;exact be ((abs_nonneg _).trans (ch c b d hd.1 ng).1.le)
      simp [van]
  dsimp only [h]
  rw [integral_smul];simp_rw [db];congr 1
  by_cases ce:0≤C
  · rw [intervalIntegral.integral_of_le (a:=-C) (b:=C) (by linarith)]
    symm;apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro c out
    have van (b:ℝ):F (hurwitzMatrixChart (c,d) b)=0:=by
      by_contra ng;have z:=abs_lt.mp (ch c b d hd.1 ng).2.1;exact out ⟨z.1,z.2.le⟩
    simp [van]
  · have van (c b:ℝ):F (hurwitzMatrixChart (c,d) b)=0:=by
      by_contra ng;exact ce ((abs_nonneg _).trans (ch c b d hd.1 ng).2.1.le)
    simp [van]

theorem hurwitz_overlap_haar_box (p N K L:ℕ) {α β η:ℝ}
    (ap:0<α) (bp:0<β) (ep:0<η) (eh:η≤1/32) (ab:α*β≤η)
    (kb:4*α<(K:ℝ)/p) (lc:4*β<(L:ℝ)/p) (nr:1+16*η≤(N:ℝ)/p):
    ((6/π^2:ℝ):ℂ)*(∫d in Ioc (0:ℝ) (N/(p:ℝ)),d⁻¹ • hurwitzBilinearSlice p L K
      (fun d c b=>(hurwitzRealOverlap α β η (hurwitzMatrixChart (c,d) b):ℂ)) d)=1:=by
  let f:=hurwitzRealOverlap α β η
  have hi:Integrable (fun g=>(f g:ℂ)) hurwitzProbabilityHaar:=(hurwitz_overlap_integrable ap bp ep (by linarith) ab).ofReal
  have bounds (g:SL(2,ℝ)) (h:(f g:ℂ)≠0):|g 0 1|<(K:ℝ)/p ∧ |g 1 0|<(L:ℝ)/p ∧ 0<g 1 1 ∧ g 1 1≤(N:ℝ)/p:=by
    have z:=hurwitz_overlap_support ap bp ep eh ab (Complex.ofReal_ne_zero.mp h)
    obtain ⟨lo,up⟩:=abs_le.mp z.botRight
    exact ⟨z.upper.trans_lt kb,z.lower.trans_lt lc,by linarith,by linarith⟩
  have q:=signed_chart_box (fun g:SL(2,ℝ)=>(f g:ℂ)) hi bounds
  have cast:(∫g:SL(2,ℝ),(f g:ℂ) ∂hurwitzProbabilityHaar)=Complex.ofReal (∫g:SL(2,ℝ),f g ∂hurwitzProbabilityHaar):=integral_ofReal
  rw [cast,show (∫g,f g ∂hurwitzProbabilityHaar)=1 from hurwitz_overlap_mass ap bp ep (by linarith) ab,Complex.ofReal_one,Complex.real_smul] at q
  simpa only [hurwitzBilinearSlice,neg_div] using q.symm

end YoungWu
end

-- HeckeZeroSlice
section
open Real Matrix Set MeasureTheory
open scoped ContDiff Interval Classical
namespace YoungWu

noncomputable def hurwitzZeroDensity (α β η:ℝ) (d c b:ℝ):ℂ:=
  (((π^2/6)/(α*β*η):ℝ):ℂ)*hurwitzZeroQ (((α*β,α*β/η,η),b/α,c/β),(d-1)/η)

theorem hurwitz_zero_field_density {α β η:ℝ} (ep:0<η) (eh:η≤1/136) (d c b:ℝ):
    hurwitzZeroField α β η d c b=(d:ℂ)*hurwitzZeroDensity α β η d c b:=by
  have e:1+η*((d-1)/η)=d:=by field_simp;ring
  have h:=hurwitz_zero_Q_density (α*β) (α*β/η) η (b/α) (c/β) ((d-1)/η) ep.le eh
  rw [e,Complex.real_smul] at h
  dsimp only [hurwitzZeroField,hurwitzZeroDensity];rw [←h];ring

theorem hurwitz_zero_slice_integrable (p K L:ℕ) {α β η:ℝ} (ep:0<η) (eh:η≤1/136) (R:ℝ):
    IntegrableOn (fun d:ℝ=>d⁻¹ • hurwitzBilinearSlice p L K (hurwitzZeroField α β η) d) (Ioc 0 R):=by
  let G:=hurwitzZeroDensity α β η
  have g:Continuous (fun v:(ℝ×ℝ)×ℝ=>G v.1.1 v.1.2 v.2):=by
    have q:=hurwitz_zero_Q_smooth.continuous
    dsimp only [G,hurwitzZeroDensity]
    fun_prop
  have h:Continuous (fun v:ℝ×ℝ=>∫b in -(K:ℝ)/p..(K:ℝ)/p,G v.1 v.2 b):=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' g _ _
  have k:Continuous (fun d:ℝ=>hurwitzBilinearSlice p L K G d):=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h _ _
  apply ((k.continuousOn.integrableOn_compact (K:=Icc (0:ℝ) R) isCompact_Icc).mono_set Ioc_subset_Icc_self).congr
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with d hd
  simp only [hurwitzBilinearSlice,hurwitz_zero_field_density ep eh,intervalIntegral.integral_const_mul,Complex.real_smul,Complex.ofReal_inv]
  rw [←mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hd.1.ne'),one_mul]

theorem hurwitz_zero_slice_value (p N K L:ℕ) {α β η:ℝ}
    (ap:0<α) (bp:0<β) (ep:0<η) (eh:η≤1/136) (ab:α*β≤η)
    (kb:4*α<(K:ℝ)/p) (lc:4*β<(L:ℝ)/p) (nr:1+16*η≤(N:ℝ)/p):
    ((6/π^2:ℝ):ℂ)*(∫d in Ioc (0:ℝ) (N/(p:ℝ)),d⁻¹ • hurwitzBilinearSlice p L K
      (hurwitzZeroField α β η) d)=1:=by
  refine Eq.trans ?_ (hurwitz_overlap_haar_box p N K L ap bp ep (by linarith) ab kb lc nr)
  apply congrArg (fun v:ℂ=>((6/π^2:ℝ):ℂ)*v)
  apply setIntegral_congr_fun measurableSet_Ioc
  intro d hd
  have e:=hurwitz_zero_field_actual ap bp ep eh ab d
  simp only [hurwitzBilinearSlice,fun c b=>e c b hd.1]
end YoungWu
end

-- HeckeZeroSample
section
open Real Finset MeasureTheory
open scoped ContDiff Classical
namespace YoungWu

private def coord (K:ℕ):Finset ℤ:=Ioc (-(K:ℤ)) (K:ℤ)

private theorem coord_card (K:ℕ):((coord K).card:ℝ)=2*K:=by
  have h:=Int.card_Ioc_of_le (-(K:ℤ)) (K:ℤ) (by omega)
  have e:((coord K).card:ℤ)=2*K:=by dsimp only [coord];omega
  exact_mod_cast e

theorem hurwitz_zero_grid_density:
    ∃C:ℝ,0≤C ∧ ∀(p K L:ℕ),0<p→∀{α β η:ℝ},0<α→0<β→0<η→η≤1/136→α*β≤η→
      (K:ℝ)/p≤5*α→(L:ℝ)/p≤5*β→∃f:ℝ→ℂ,ContDiff ℝ ∞ f ∧
      (∀d:ℝ,hurwitzBilinearGrid p L K (hurwitzZeroField α β η) d=(d:ℂ)*f d) ∧
      (∀t:ℝ,‖f t‖≤C/η) ∧ (∀R:ℝ,(∫t in Set.Ioc 0 R,‖deriv f t‖)≤C/η):=by
  obtain ⟨B,b0,W⟩:=hurwitz_zero_variation
  let C:=100*(π^2/6)*B
  refine ⟨C,by dsimp only [C];positivity,?_⟩
  intro p K L pp α β η ap bp ep eh ab kb lc
  let S:=coord L ×ˢ coord K
  let a:=fun z:ℤ×ℤ=>(((α*β,α*β/η,η),(z.2:ℝ)/p/α,(z.1:ℝ)/p/β):HurwitzHeckeOverlapParams)
  let m:ℝ:=((p:ℝ)^2)⁻¹*((π^2/6)/(α*β*η))
  have pr:0<(p:ℝ):=by exact_mod_cast pp
  have mb:0 ≤ m:=by dsimp only [m];positivity
  have normc {z:ℤ} {A:ℕ} {r:ℝ} (rp:0<r) (k:(A:ℝ)/p≤5*r) (hz:z∈coord A):|(z:ℝ)/p/r|≤5:=by
    have az:|z|≤(A:ℤ):=abs_le.mpr ⟨(mem_Ioc.mp hz).1.le,(mem_Ioc.mp hz).2⟩
    have e:|(z:ℝ)|≤(A:ℝ):=by exact_mod_cast az
    rw [abs_div,abs_div,abs_of_pos pr,abs_of_pos rp]
    exact (div_le_iff₀ rp).mpr ((div_le_div_of_nonneg_right e pr.le).trans k)
  have par (z:ℤ×ℤ) (hz:z∈S):‖a z‖≤20:=hurwitz_zero_params_norm ap bp ep (by linarith) ab
    (normc ap kb (mem_product.mp hz).2) (normc bp lc (mem_product.mp hz).1)
  have card:(S.card:ℝ)=(2*L:ℝ)*(2*K):=by simp only [S,card_product,Nat.cast_mul,coord_card]
  have cost:m*S.card*B≤C/η:=by
    rw [card]
    calc
      _=(4*(π^2/6)*B/(α*β*η))*(((K:ℝ)/p)*((L:ℝ)/p)):=by dsimp only [m];ring
      _≤(4*(π^2/6)*B/(α*β*η))*((5*α)*(5*β)):=by gcongr
      _=C/η:=by dsimp only [C];field_simp;ring
  obtain ⟨smooth,ht,hv⟩:=W S a par mb ep
  refine ⟨_,smooth,?_,fun t=>(ht t).trans cost,fun R=>(hv R).trans cost⟩
  intro d
  rw [hurwitzBilinearGrid,Complex.real_smul,hurwitzZeroCombination]
  simp only [S,coord,sum_product,hurwitz_zero_field_density ep eh,hurwitzZeroDensity]
  simp_rw [←mul_sum]
  dsimp only [a,m];push_cast;ring
end YoungWu
end

-- HeckeZeroApprox
section
open Real Finset MeasureTheory
open scoped Classical
namespace YoungWu

private theorem normalization (p:ℕ) (pp:0<p):
    let A:ℝ:=(p:ℝ)^2/((p:ℝ)+1)^2
    0≤A ∧ A≤1 ∧ 1-A≤3/(p:ℝ):=by
  intro A
  have pr:0<(p:ℝ):=Nat.cast_pos.mpr pp
  dsimp only [A]
  refine ⟨by positivity,(div_le_one (by positivity)).mpr (by nlinarith),?_⟩
  field_simp; nlinarith [sq_nonneg (p:ℝ)]

noncomputable def hurwitzZeroMean (p N K L:ℕ) (α β η:ℝ):ℂ:=
  (((p:ℝ)^2/((p:ℝ)+1)^2:ℝ):ℂ)*∑q∈Icc 1 N,
    hurwitzBilinearGrid p L K (hurwitzZeroField α β η) (q/(p:ℝ))*((q.totient:ℂ)/(q:ℂ)^2)

theorem hurwitz_zero_mean_one:
    ∃H:ℝ,0≤H ∧ ∀(p N K L:ℕ),0<p→p≤N→N≤3*p→0<K→0<L→
      ∀{α β η:ℝ},0<α→0<β→0<η→η≤1/136→α*β≤η→
      4*α<(K:ℝ)/p→(K:ℝ)/p≤5*α→4*β<(L:ℝ)/p→(L:ℝ)/p≤5*β→1+16*η≤(N:ℝ)/p→
      ‖hurwitzZeroMean p N K L α β η-1‖≤H*((3+log (N:ℝ))/(p*η)+1/(K:ℝ)+1/(L:ℝ)):=by
  obtain ⟨B,b0,raw⟩:=hurwitz_zero_grid_density
  obtain ⟨D,d0,lip⟩:=hurwitz_zero_field_lip
  let c:ℝ:=6/π^2
  let H:ℝ:=(4+9*c)*B+7200*c*D
  have c0:0≤c:=by dsimp [c];positivity
  refine ⟨H,by dsimp only [H];positivity,?_⟩
  intro p N K L pp pn np kp lp α β η ap bp ep small ab kl ku ll lu nr
  obtain ⟨f,sm,eqn,height,variation⟩:=raw p K L pp ap bp ep small ab ku lu
  let A:ℝ:=(p:ℝ)^2/((p:ℝ)+1)^2
  let G:=hurwitzBilinearGrid p L K (hurwitzZeroField α β η)
  let z:=fun q:ℕ=>G (q/(p:ℝ))*((q.totient:ℂ)/(q:ℂ)^2)
  let R:ℝ:=N/(p:ℝ)
  let I:=Set.Ioc (0:ℝ) R
  let X:ℝ:=(3+log (N:ℝ))/(p*η)
  let Y:ℝ:=1/(K:ℝ)+1/(L:ℝ)
  have pr:0<(p:ℝ):=Nat.cast_pos.mpr pp
  have kr:0<(K:ℝ):=Nat.cast_pos.mpr kp
  have lr:0<(L:ℝ):=Nat.cast_pos.mpr lp
  have Lg:0≤log (N:ℝ):=log_nonneg (by exact_mod_cast pp.trans_le pn)
  have xp:0≤X:=by dsimp only [X];positivity
  have yp:0≤Y:=by dsimp only [Y];positivity
  have ax:=normalization p pp
  have r0:0≤R:=by dsimp [R];positivity
  have r3:R≤3:=(div_le_iff₀ pr).mpr (by exact_mod_cast np)
  have win:(1/2:ℝ)≤1-18*η:=by linarith
  let M:ℝ:=D/(α*β*η)
  have m0:0 ≤ M:=by dsimp [M];positivity
  have est:=hurwitz_square_zero_haar_grid p N L K pp pn lp kp _ f (sm.of_le (by simp))
    (fun d _=>eqn d) (show 0<1-18*η by linarith) (show 1-18*η≤1+18*η by linarith) m0
    (hurwitz_zero_field_outside ep) (lip ap bp ep small ab p K L pp ku lu) (hurwitz_zero_slice_integrable p K L ep small R)
  have ref:=hurwitz_zero_slice_value p N K L ap bp ep small ab kl ll nr
  dsimp only at est
  rw [ref] at est
  have area:4*(L:ℝ)*K/(p:ℝ)^2≤100*α*β:=by
    calc
      _=4*((K:ℝ)/p)*((L:ℝ)/p):=by ring
      _≤4*(5*α)*(5*β):=by gcongr
      _=_:=by ring
  have er1:((3+log (N:ℝ))/(p:ℝ))*(‖f R‖+∫d in I,‖deriv f d‖)≤2*B*X:=by
    calc
      _≤((3+log (N:ℝ))/(p:ℝ))*(B/η+B/η):=mul_le_mul_of_nonneg_left (add_le_add (height _) (variation _)) (by positivity)
      _=_:=by dsimp only [X];ring
  have scale:1/((p:ℝ)*η)≤X:=by
    apply div_le_div_of_nonneg_right _ (by positivity);linarith
  have small1:‖f 1‖/p≤B*X:=by
    calc
      _≤(B/η)/p:=div_le_div_of_nonneg_right (height _) pr.le
      _=B*(1/((p:ℝ)*η)):=by ring
      _≤_:=mul_le_mul_of_nonneg_left scale b0
  have fi:‖∫d in I,f d‖≤(B/η)*R:=by
    have mR:volume.real I=R:=by rw [Real.volume_real_Ioc_of_le r0,sub_zero]
    rw [←mR];exact norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top (fun d _=>height d)
  have mass:(1-A)*‖(c:ℂ)*(∫d in I,f d)‖≤9*c*B*X:=by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg c0]
    have lim:‖∫d in I,f d‖≤B/η*3:=fi.trans (mul_le_mul_of_nonneg_left r3 (by positivity))
    calc
      _≤(3/(p:ℝ))*(c*(B/η*3)):=mul_le_mul ax.2.2 (mul_le_mul_of_nonneg_left lim c0) (by positivity) (by positivity)
      _=(9*c*B)*(1/((p:ℝ)*η)):=by ring
      _≤_:=mul_le_mul_of_nonneg_left scale (by positivity)
  have mesh:c*((1+18*η)-(1-18*η))/(1-18*η)*((4*(L:ℝ)*K/p^2)*(M/(2*K)+M/(2*L)))≤7200*c*D*Y:=by
    have ww:c*((1+18*η)-(1-18*η))/(1-18*η)≤72*c*η:=by
      apply (div_le_iff₀ (by linarith)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left win (show 0≤72*c*η by positivity)]
    calc
      _≤(72*c*η)*((100*α*β)*(M/(2*K)+M/(2*L))):=mul_le_mul ww (mul_le_mul_of_nonneg_right area (by positivity)) (by positivity) (by positivity)
      _=(3600*c*D)*Y:=by dsimp only [M,Y];field_simp;ring
      _≤_:=by nlinarith only [mul_nonneg (mul_nonneg c0 d0) yp]
  have regular:‖(A:ℂ)*(∑q∈(Icc 1 N).erase p,z q)-1‖≤(3+9*c)*B*X+7200*c*D*Y:=by
    apply est.trans
    linarith only [er1,small1,mass,mesh]
  have eqp:z p=f 1*((p.totient:ℂ)/(p:ℂ)^2):=by
    dsimp only [z,G];rw [div_self pr.ne',eqn,Complex.ofReal_one,one_mul]
  have special:‖(A:ℂ)*z p‖≤B*X:=by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ax.1,eqp,norm_mul,norm_div,norm_pow,Complex.norm_natCast,Complex.norm_natCast]
    apply (mul_le_of_le_one_left (by positivity) ax.2.1).trans
    calc
      _≤‖f 1‖*((p:ℝ)/(p:ℝ)^2):=by gcongr;exact_mod_cast Nat.totient_le p
      _=‖f 1‖/p:=by field_simp
      _≤_:=small1
  change ‖(A:ℂ)*(∑q∈Icc 1 N,z q)-1‖≤_
  rw [←sum_erase_add _ _ (mem_Icc.mpr ⟨pp,pn⟩ : p∈Icc 1 N),mul_add,show (A:ℂ)*_+(A:ℂ)*z p-1=((A:ℂ)*(∑q∈(Icc 1 N).erase p,z q)-1)+(A:ℂ)*z p by ring]
  apply (norm_add_le ..).trans ((add_le_add regular special).trans _)
  change _≤H*(X+1/K+1/L)
  rw [show X+1/(K:ℝ)+1/(L:ℝ)=X+Y by dsimp only [Y];ring]
  dsimp only [H]
  nlinarith only [mul_nonneg (mul_nonneg (by positivity : 0≤4+9*c) b0) yp,mul_nonneg (mul_nonneg c0 d0) xp]

end YoungWu
end

-- HeckeOverlapSize
section
open Real Matrix Set MeasureTheory Finset
open scoped Classical MatrixGroups ENNReal YoungWu.HurwitzOrbit
namespace YoungWu

theorem hurwitz_bump_height:
    ∃C:ℝ,0≤C ∧ ∀ {α β η:ℝ},0<α→0<β→0<η→η≤1/2→α*β≤η→∀g:SL(2,ℝ),
      hurwitzRealBump α β η g≤C/(α*β*η):=by
  obtain ⟨M,bnd⟩:=isCompact_Icc.exists_bound_of_continuousOn (s:=Set.Icc (-(1:ℝ)) 1) hurwitz_unit_cutoff.1.continuous.continuousOn
  let B:=max M 1
  have bp:0≤B:=(by norm_num:(0:ℝ)≤1).trans (le_max_right ..)
  have f (x:ℝ):hurwitzUnitCutoff x≤B:=by
    by_cases h:|x|<1
    · exact (le_abs_self _).trans ((bnd x ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2.le⟩).trans (le_max_left ..))
    · rw [hurwitz_unit_cutoff.2.2.1 x (le_of_not_gt h)];exact bp
  let C:ℝ:=(π^2/6)*2*B^3
  refine ⟨C,by dsimp only [C];positivity,?_⟩
  intro α β η a b e eh ab g
  by_cases z:hurwitzRealBump α β η g=0
  · rw [z];dsimp only [C];positivity
  have h:=abs_le.mp (hurwitz_real_bump_support a b e eh ab z).2.2.2
  have d:g 1 1≤2:=by linarith only [h.2,eh]
  have d0:0≤g 1 1:=by linarith only [h.1,eh]
  unfold hurwitzRealBump hurwitzHeckeChartBump
  calc
    _≤(π^2/6)/(α*β*η)*2*B*B*B:=by
      gcongr <;> first | exact f _ | exact hurwitz_unit_cutoff.2.1 _
    _=C/(α*β*η):=by dsimp only [C];ring

theorem hurwitz_overlap_height:
    ∃C:ℝ,0≤C ∧ ∀ {α β η:ℝ},0<α→0<β→0<η→η≤1/2→α*β≤η→∀g:SL(2,ℝ),
      ‖(hurwitzRealOverlap α β η g:ℂ)‖≤C/(α*β*η):=by
  obtain ⟨C,c0,W⟩:=hurwitz_bump_height
  refine ⟨C,c0,?_⟩
  intro α β η a b e eh ab g
  let f:=hurwitzPositiveBump α β η
  let K:=C/(α*β*η)
  have k0:0≤K:=by dsimp [K];positivity
  have bound:(∫⁻x,f (g*x)*f x ∂hurwitzProbabilityHaar)≤ENNReal.ofReal K:=by
    calc
      _≤∫⁻x,ENNReal.ofReal K*f x ∂hurwitzProbabilityHaar:=lintegral_mono (fun x=>mul_le_mul_left (ENNReal.ofReal_le_ofReal (W a b e eh ab (g*x))) _)
      _=_:=by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,show (∫⁻x,f x ∂hurwitzProbabilityHaar)=1 from hurwitz_real_bump_lmass a b e eh ab,mul_one]
  rw [Complex.norm_real,hurwitzRealOverlap,Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top bound).trans_eq (ENNReal.toReal_ofReal k0)

private theorem side_card (p:ℕ) {α:ℝ} (a:1≤α*p):
    ((hurwitzHeckeOffInterval p α).card:ℝ)≤9*α*p:=by
  let u:=4*α*p
  have up:0≤u:=by dsimp [u];linarith
  have pos:(0:ℤ)≤⌊u⌋:=Int.floor_nonneg.mpr up
  have e:⌈-u⌉≤⌊u⌋+1:=by rw [Int.ceil_neg];omega
  have cs:=Int.card_Icc_of_le _ _ e
  change ((Finset.Icc ⌈-u⌉ ⌊u⌋).card:ℝ)≤_
  have r:((Finset.Icc ⌈-u⌉ ⌊u⌋).card:ℝ)=(⌊u⌋:ℝ)+1-(⌈-u⌉:ℝ):=by exact_mod_cast cs
  rw [r,Int.ceil_neg,Int.cast_neg];have h:=Int.floor_le u;dsimp [u] at h ⊢;linarith

noncomputable def hurwitzPhysicalDFT (p q:ℕ) [NeZero q] (α β η:ℝ) (r s:ZMod q):ℂ:=
  hurwitzHeckeDoubleDft (hurwitzHeckeResidueWeight (hurwitzHeckeOffBox p α β)
    (hurwitzHeckeSliceWeight (fun g=>(hurwitzRealOverlap α β η g:ℂ)) p q)) r s/(q:ℂ)^2

theorem hurwitz_physical_dft_height:
    ∃C:ℝ,0≤C ∧ ∀ (p q:ℕ) [NeZero q],0<p→ ∀ {α β η:ℝ},0<α→0<β→0<η→η≤1/32→α*β≤η→
      1≤α*p→1≤β*p→∀r s:ZMod q,‖hurwitzPhysicalDFT p q α β η r s‖≤C/η:=by
  obtain ⟨B,b0,W⟩:=hurwitz_overlap_height
  refine ⟨324*B,by positivity,?_⟩
  intro p q _ pp α β η a b e eh ab pa pb r s
  let S:=hurwitzHeckeOffBox p α β
  let w:=hurwitzHeckeSliceWeight (fun g=>(hurwitzRealOverlap α β η g:ℂ)) p q
  have pq:(0:ℝ)<p:=by exact_mod_cast pp
  have q0:(0:ℝ)<q:=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have card:(S.card:ℝ)≤81*α*β*p^2:=by
    simp only [S,hurwitzHeckeOffBox,card_product,Nat.cast_mul]
    apply (mul_le_mul (side_card p pa) (side_card p pb) (Nat.cast_nonneg _) (by positivity)).trans_eq
    ring
  unfold hurwitzPhysicalDFT
  rw [hurwitz_hecke_dft_integer_char]
  by_cases small:(q:ℝ)<(p:ℝ)/2
  · have van (z:ℤ×ℤ):w z=0:=by
      by_contra nz
      have ng:hurwitzRealOverlap α β η (hurwitzMatrixChart ((z.2:ℝ)/p,(q:ℝ)/p) ((z.1:ℝ)/p))≠0:=fun h=>nz (by simp [w,hurwitzHeckeSliceWeight,h])
      have d:=(hurwitz_overlap_support a b e eh ab ng).botRight
      rw [hurwitz_matrix_chart_basic _ _ _ (div_pos q0 pq).ne'] at d
      change |(q:ℝ)/p-1|≤16*η at d
      have cut:(q:ℝ)/p<1/2:=(div_lt_iff₀ pq).mpr (by linarith)
      linarith only [(abs_le.mp d).1,eh,cut]
    change ‖(∑z∈S,_*w z)/_‖≤_
    simp only [van,mul_zero,sum_const_zero,zero_div,norm_zero];positivity
  · rw [norm_div,norm_pow,Complex.norm_natCast]
    apply (div_le_iff₀ (sq_pos_of_pos q0)).mpr
    have raw:‖∑z∈S,ZMod.stdAddChar (-((z.1:ZMod q)*r+(z.2:ZMod q)*s))*w z‖≤(S.card:ℝ)*(B/(α*β*η)):=by
      apply (norm_sum_le ..).trans
      rw [←nsmul_eq_mul,←sum_const];apply sum_le_sum;intro z _
      rw [norm_mul,show ‖ZMod.stdAddChar (-((z.1:ZMod q)*r+(z.2:ZMod q)*s))‖=1 from Circle.norm_coe _,one_mul]
      exact W a b e (by linarith) ab _
    apply raw.trans
    calc
      _≤(81*α*β*p^2)*(B/(α*β*η)):=mul_le_mul_of_nonneg_right card (by positivity)
      _=(324*B/η)*((p:ℝ)/2)^2:=by field_simp;ring
      _≤_:=mul_le_mul_of_nonneg_left (sq_le_sq₀ (by positivity) q0.le |>.mpr (le_of_not_gt small)) (by positivity)

end YoungWu
end

-- HeckeZeroMode
section
open Real Finset MeasureTheory
open scoped Classical
namespace YoungWu
open private interval_mem from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part043HeckeCongruenceSlice

noncomputable def hurwitzActualZeroMode (p N:ℕ) (α β η:ℝ):ℂ:=
  (∑j∈range N,hurwitzPhysicalDFT p (j+1) α β η 0 0 *
    estKloosterman (0:ZMod (j+1)) (-(p:ZMod (j+1))^2*0))/((p:ℂ)+1)^2

private theorem zero_kloosterman (q:ℕ) [NeZero q]:
    estKloosterman (0:ZMod q) 0=(q.totient:ℂ):=by
  simp [estKloosterman,ZMod.card_units_eq_totient]

private theorem integer_box (p q K L:ℕ) (pp:0<p) (qp:0<q) {α β η:ℝ}
    (ap:0<α) (bp:0<β) (ep:0<η) (eh:η≤1/136) (ab:α*β≤η)
    (kb:4*α<(K:ℝ)/p) (lc:4*β<(L:ℝ)/p):
    let w:=hurwitzHeckeSliceWeight (fun g=>(hurwitzRealOverlap α β η g:ℂ)) p q
    (∑z∈hurwitzHeckeOffBox p α β,w z)=
      ((p:ℂ)^2)*hurwitzBilinearGrid p L K (hurwitzZeroField α β η) (q/(p:ℝ)):=by
  intro w
  have pr:0<(p:ℝ):=Nat.cast_pos.mpr pp
  have qr:0<(q:ℝ):=Nat.cast_pos.mpr qp
  let rect:=Ioc (-(K:ℤ)) (K:ℤ) ×ˢ Ioc (-(L:ℤ)) (L:ℤ)
  have subc {b:ℤ} {A:ℕ} {r:ℝ} (k:4*r<(A:ℝ)/p) (h:b∈hurwitzHeckeOffInterval p r):
      b∈Ioc (-(A:ℤ)) (A:ℤ):=by
    have x:=((interval_mem ..).mp h).trans_lt ((lt_div_iff₀ pr).mp k)
    obtain ⟨lo,up⟩:=abs_lt.mp x
    exact mem_Ioc.mpr ⟨by exact_mod_cast lo,by exact_mod_cast up.le⟩
  have sub:hurwitzHeckeOffBox p α β⊆rect:=by
    intro z h;exact mem_product.mpr ⟨subc kb (mem_product.mp h).1,subc lc (mem_product.mp h).2⟩
  rw [sum_subset sub (by
    intro z _ out
    by_contra h
    have s:=hurwitz_overlap_support ap bp ep (by linarith) ab (Complex.ofReal_ne_zero.mp h)
    change HurwitzHeckeEntryWindow _ _ _ (hurwitzMatrixChart ((z.2:ℝ)/p,(q:ℝ)/p) ((z.1:ℝ)/p)) at s
    rw [hurwitz_matrix_chart_basic _ _ _ (div_pos qr pr).ne'] at s
    have a:|(z.1:ℝ)/p|≤4*α:=s.upper
    have b:|(z.2:ℝ)/p|≤4*β:=s.lower
    rw [abs_div,abs_of_pos pr] at a b
    exact out (mem_product.mpr ⟨(interval_mem ..).mpr ((div_le_iff₀ pr).mp a),(interval_mem ..).mpr ((div_le_iff₀ pr).mp b)⟩))]
  simp only [rect,sum_product,hurwitzBilinearGrid,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_natCast]
  rw [mul_inv_cancel_left₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr pp.ne')),sum_comm]
  apply sum_congr rfl;intro c _;apply sum_congr rfl;intro b _
  exact (hurwitz_zero_field_actual ap bp ep eh ab _ _ _ (div_pos qr pr)).symm

theorem hurwitz_actual_zero_eq (p N K L:ℕ) (pp:0<p) {α β η:ℝ}
    (ap:0<α) (bp:0<β) (ep:0<η) (eh:η≤1/136) (ab:α*β≤η)
    (kb:4*α<(K:ℝ)/p) (lc:4*β<(L:ℝ)/p):
    hurwitzActualZeroMode p N α β η=hurwitzZeroMean p N K L α β η:=by
  let G:=hurwitzBilinearGrid p L K (hurwitzZeroField α β η)
  let u:=fun q:ℕ=>G (q/(p:ℝ))*((q.totient:ℂ)/(q:ℂ)^2)
  have aux (j:ℕ):hurwitzPhysicalDFT p (j+1) α β η 0 0*
      estKloosterman (0:ZMod (j+1)) (-(p:ZMod (j+1))^2*0)=(p:ℂ)^2*u (j+1):=by
    rw [mul_zero,zero_kloosterman,hurwitzPhysicalDFT,hurwitz_hecke_dft_integer_char]
    simp only [mul_zero,add_zero,neg_zero,AddChar.map_zero_eq_one,one_mul]
    rw [integer_box p (j+1) K L pp (Nat.succ_pos _) ap bp ep eh ab kb lc]
    dsimp only [u,G];ring
  rw [hurwitzActualZeroMode]
  simp_rw [aux,←mul_sum]
  have re:(∑j∈range N,u (j+1))=∑q∈Icc 1 N,u q:=by
    rw [←Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range]
    simp [Nat.add_comm]
  rw [re,hurwitzZeroMean];push_cast;change _=_*(∑q∈Icc 1 N,u q);ring

end YoungWu
end

-- HeckeTrueZero
section
open Real Finset
open scoped Classical
namespace YoungWu

theorem hurwitz_hecke_true_zero:
    ∃H:ℝ,0≤H ∧ ∀(p:ℕ),0<p→∀{α β η:ℝ},0<α→0<β→0<η→η≤1/136→α*β≤η→1≤α*p→1≤β*p→
      ‖hurwitzActualZeroMode p ⌈(5/2:ℝ)*p⌉₊ α β η-1‖≤
      H*((3+log (3*(p:ℝ)))/(p*η)+1/(p*α)+1/(p*β)):=by
  obtain ⟨H,h0,W⟩:=hurwitz_zero_mean_one
  refine ⟨H,h0,?_⟩
  intro p pp α β η ap bp ep small ab pa pb
  have pr:0<(p:ℝ):=Nat.cast_pos.mpr pp
  let N:=⌈(5/2:ℝ)*p⌉₊
  let k:=fun r:ℝ=>⌊4*r*p⌋₊+1
  have bounds {r:ℝ} (rp:0<r) (contact:1≤r*p):
      4*r<(k r:ℝ)/p ∧ (k r:ℝ)/p≤5*r ∧ 1/(k r:ℝ)≤1/(p*r):=by
    have a:4*r*p<(k r:ℝ):=by simpa [k] using Nat.lt_floor_add_one (4*r*p)
    have b:(k r:ℝ)≤4*r*p+1:=by simpa [k] using add_le_add_right (Nat.floor_le (show 0≤4*r*p by positivity)) 1
    exact ⟨(lt_div_iff₀ pr).mpr a,(div_le_iff₀ pr).mpr (by linarith),(one_div_le_one_div_of_le (mul_pos pr rp) (by nlinarith only [a,contact]))⟩
  obtain ⟨kl,ku,ki⟩:=bounds ap pa
  obtain ⟨ll,lu,li⟩:=bounds bp pb
  have nr:(5/2:ℝ)*p≤(N:ℝ):=Nat.le_ceil _
  have nn:N≤3*p:=Nat.ceil_le.mpr (by push_cast;linarith)
  have pn:p≤N:=by exact_mod_cast (show (p:ℝ)≤N by linarith)
  have high:1+16*η≤(N:ℝ)/p:=(le_div_iff₀ pr).mpr (by nlinarith only [nr,mul_le_mul_of_nonneg_right small pr.le,pr])
  have e:=W p N (k α) (k β) pp pn nn (Nat.succ_pos _) (Nat.succ_pos _) ap bp ep small ab kl ku ll lu high
  rw [hurwitz_actual_zero_eq p N (k α) (k β) pp ap bp ep small ab kl ll]
  apply e.trans
  have logn:log (N:ℝ)≤log (3*(p:ℝ)):=log_le_log (pr.trans_le (by exact_mod_cast pn)) (by exact_mod_cast nn)
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (div_le_div_of_nonneg_right (by linarith only [logn]) (by positivity)) ki) li) h0
end YoungWu
end

-- HeckeTrueCentralSpectrum
section
open Complex Finset
open scoped ContDiff
namespace YoungWu
open private interval_mem from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part043HeckeCongruenceSlice

def hurwitzHeckeCoreParams : Set HurwitzHeckeOverlapParams :=
  Set.Icc ((0,0,0),-4,-4) ((1,1,1),4,4)

noncomputable def hurwitzHeckeActualDFT (p q:ℕ) [NeZero q] (α β η:ℝ)
    (r s:ZMod q) : ℂ :=
  hurwitzHeckeDoubleDft
    (hurwitzHeckeResidueWeight (hurwitzHeckeOffBox p α β)
      (hurwitzHeckeSliceWeight (fun g=>(hurwitzRealOverlap α β η g:ℂ)) p q)) r s

theorem hurwitz_hecke_true_central_spectrum {ε:ℝ} (he:0<ε) (T:ℝ) :
    ∃ D:ℝ,0≤D ∧ ∀ (p:ℕ) [Fact p.Prime] (F J α β η:ℝ)
      (S:Finset (ℕ×ℤ)) (τ:ℤ),
      0≤F → 0≤J → F*J≤p → 0<α → 0<β → 0<η → η≤1/136 → α*β≤η → (τ=1 ∨ τ= -1) →
      (∀ z∈S,z.1<p) →
      (∀ z∈S,(z.1:ℝ)∈Set.Ioc F (2*F) ∧ (z.2.natAbs:ℝ)∈Set.Ioc J (2*J)) →
      (∀ v∈hurwitzHeckeOffBox p α β,∀z∈S, |η*hurwitzHeckePhysicalPhase p τ v z|≤T) →
      ‖∑ z∈S,∑ i∈range ⌈(5/2:ℝ)*(p:ℝ)⌉₊,
        hurwitzHeckeActualDFT p (i+1) α β η ((-τ*z.2:ℤ):ZMod (i+1)) ((τ*(z.1:ℤ):ℤ):ZMod (i+1))/
          ((i+1:ℕ):ℂ)^2 * integerEstKloosterman (i+1) (-τ*z.2) (-((p^2:ℕ):ℤ)*(τ*(z.1:ℤ)))‖≤
      (((Real.pi^2/6)/(α*β*η))*((hurwitzHeckeOffBox p α β).card:ℝ)/(p:ℝ)^2)*
      (D*((p:ℝ)^2*(4*F*J)*p)^ε*(8*F*J)^ε*(η*η⁻¹^9)*Real.sqrt (F*J)*
        (p:ℝ)*Real.sqrt p*(1+Real.log p)) := by
  let P:=hurwitzHeckeOverlapProfile hurwitzHeckeTensorCut
  have PS : ContDiff ℝ ∞ P := hurwitz_hecke_overlap_profile_smooth _ hurwitz_hecke_tensor_smooth
  obtain ⟨D,dp,band⟩:=hurwitz_hecke_physical_fourier_band hurwitzHeckeCoreParams isCompact_Icc P PS 17 T
    (fun a _ z hz=>hurwitz_hecke_overlap_profile_support _ a z hz) he
  refine ⟨D,dp,?_⟩
  intro p _ F J α β η S τ f0 j0 cap ap bp ep small ab sg short box phase
  let a:=fun v:ℤ×ℤ => (((α*β,α*β/η,η),(v.1:ℝ)/(p*α),(v.2:ℝ)/(p*β)):HurwitzHeckeOverlapParams)
  let M:=hurwitzHeckeOffBox p α β
  let L:ℝ:=(Real.pi^2/6)/(α*β*η)
  let u:=fun i:ℕ=>((i+1:ℕ):ℝ)/p
  have pp:(0:ℝ)<p:=Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have par (v:ℤ×ℤ) (hv:v∈M) : a v∈hurwitzHeckeCoreParams := by
    have xb := (interval_mem ..).mp (mem_product.mp hv).1
    have yb := (interval_mem ..).mp (mem_product.mp hv).2
    have dd {x:ℤ} {h:ℝ} (hp:0<h) (b:|(x:ℝ)|≤4*h*p) : -4≤(x:ℝ)/(p*h) ∧ (x:ℝ)/(p*h)≤4 := by
      apply abs_le.mp;rw [abs_div,abs_of_pos (mul_pos pp hp),div_le_iff₀ (mul_pos pp hp)];linarith only [b]
    have xx:=dd ap xb;have yy:=dd bp yb
    change (((0:ℝ),0,0),-4,-4)≤a v ∧ a v≤((1,1,1),4,4)
    exact ⟨⟨⟨by positivity,by positivity,ep.le⟩,xx.1,yy.1⟩,
      ⟨⟨by linarith,(div_le_one ep).mpr ab,by linarith⟩,xx.2,yy.2⟩⟩
  have bd:=band p F J η S M a τ f0 j0 cap ep (by linarith) (by linarith) sg short box par phase
  let W:=fun (i:ℕ) (v:ℤ×ℤ) => P (a v,(u i-1)/η)
  have eqv (i:ℕ) (v:ℤ×ℤ) : hurwitzHeckeSliceWeight (fun g=>(hurwitzRealOverlap α β η g:ℂ)) p (i+1) v=
      (L:ℂ)*W i v := by
    let t := (u i-1)/η
    have e:1+η*t=u i := by dsimp only [t];field_simp;ring
    have epos : 0<1+η*t := by rw [e];dsimp [u];positivity
    have z:=hurwitz_hecke_true_overlap_profile ap bp ep small ab ((v.1:ℝ)/(p*α)) ((v.2:ℝ)/(p*β)) t epos
    rw [e,show α*((v.1:ℝ)/(p*α))=(v.1:ℝ)/p by field_simp,
      show β*((v.2:ℝ)/(p*β))=(v.2:ℝ)/p by field_simp] at z
    exact z
  have dft (i:ℕ) (r s:ZMod (i+1)) : hurwitzHeckeActualDFT p (i+1) α β η r s =
      (L:ℂ)*hurwitzHeckeDoubleDft (hurwitzHeckeResidueWeight M (W i)) r s := by
    rw [hurwitzHeckeActualDFT,hurwitz_hecke_dft_integer_char,hurwitz_hecke_dft_integer_char,mul_sum]
    apply sum_congr rfl;intro v _;rw [eqv];ring
  simp_rw [dft,mul_div_assoc,mul_assoc,←mul_sum]
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by dsimp [L];positivity)]
  exact (mul_le_mul_of_nonneg_left bd (by dsimp [L];positivity)).trans_eq (by dsimp only [M,L];ring)

end YoungWu
end

-- HeckeCentralScale
section
open Real
namespace YoungWu

theorem hurwitz_hecke_central_scale {p:ℕ} [Fact p.Prime] {K U:ℝ}
    (k:(p:ℝ)^(31/100:ℝ)≤K) (u:(p:ℝ)^(31/100:ℝ)≤U)
    (small:(p:ℝ)^(-(1/2000):ℝ)≤1/136) :
    let η:=(p:ℝ)^(-(1/2000):ℝ)
    let α:=η*K^2/p
    let β:=η*U^2/p
    let R:=⌊1/(η*α)⌋₊
    let S:=⌊1/(η*β)⌋₊
    let X:=(p:ℝ)^(381/1000:ℝ)
    0<α ∧ 0<β ∧ 1≤α*p ∧ 1≤β*p ∧ (R:ℝ)≤X ∧ (S:ℝ)≤X ∧ 4*R<p ∧ 4*S<p ∧
    X^2≤p ∧ η*α*R≤1 ∧ η*β*S≤1 := by
  intro η α β R S X
  have pp:0<(p:ℝ):=Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have po:1≤(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).one_le
  have ep:0<η:=Real.rpow_pos_of_pos pp _
  have xp:0<X:=Real.rpow_pos_of_pos pp _
  have inv:η⁻¹=(p:ℝ)^(1/2000:ℝ):=by dsimp [η];rw [Real.rpow_neg pp.le,inv_inv]
  have hh:136≤η⁻¹:=by
    rw [←one_div,le_div_iff₀ ep];linarith only [small]
  have cap:4*X<(p:ℝ):=by
    have cmp : (p:ℝ)^(1/2000:ℝ)≤(p:ℝ)^(619/1000:ℝ):=Real.rpow_le_rpow_of_exponent_le po (by norm_num)
    rw [←inv] at cmp
    have id:X*((p:ℝ)^(619/1000:ℝ))=p:=by dsimp only [X];rw [←Real.rpow_add pp];norm_num
    linarith only [mul_lt_mul_of_pos_right (show 4<(p:ℝ)^(619/1000:ℝ) by linarith only [cmp,hh]) xp,id,mul_comm X ((p:ℝ)^(619/1000:ℝ))]
  have xx:X^2≤p:=by
    dsimp only [X];rw [←Real.rpow_mul_natCast pp.le]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le po (show (381/1000:ℝ)*(2:ℕ)≤1 by norm_num)
  have one (V:ℝ) (v:(p:ℝ)^(31/100:ℝ)≤V) :
      let a:=η*V^2/(p:ℝ)
      let M:=⌊1/(η*a)⌋₊
      0<a ∧ 1≤a*p ∧ (M:ℝ)≤X ∧ 4*M<p ∧ η*a*M≤1 := by
    intro a M
    have v0:0<V:=(Real.rpow_pos_of_pos pp _).trans_le v
    have a0:0<a:=by dsimp [a];positivity
    have eV:(p:ℝ)^(31/100:ℝ)*(p:ℝ)^(31/100:ℝ)≤V^2:= (mul_self_le_mul_self (by positivity) v).trans_eq (sq V).symm
    have a1:1≤a*p:=by
      have grow:=mul_le_mul_of_nonneg_left eV ep.le
      dsimp only [η] at grow
      rw [←Real.rpow_add pp,←Real.rpow_add pp] at grow
      have z:=Real.one_le_rpow po (show 0≤-(1/2000:ℝ)+(31/100+31/100) by norm_num)
      dsimp only [a];rw [div_mul_cancel₀ _ pp.ne'];exact z.trans grow
    have z:η*η*((p:ℝ)^(31/100:ℝ)*(p:ℝ)^(31/100:ℝ))*X=p:=by
      dsimp only [η,X];simp only [←Real.rpow_add pp];norm_num
    have lo:p≤η*η*V^2*X:=by rw [←z];gcongr
    have fin:(1:ℝ)/(η*a)≤X:=by
      apply (div_le_iff₀ (mul_pos ep a0)).mpr
      dsimp only [a]
      calc
        (1:ℝ)=p/(p:ℝ):=by field_simp
        _ ≤ (η*η*V^2*X)/(p:ℝ):=div_le_div_of_nonneg_right lo pp.le
        _ = _:=by ring
    have fl:(M:ℝ)≤1/(η*a):=Nat.floor_le (by positivity)
    have lim:4*M<p:=by
      have h:(4:ℝ)*(M:ℝ)<p:=lt_of_le_of_lt (by gcongr;exact fl.trans fin) cap
      exact_mod_cast h
    exact ⟨a0,a1,fl.trans fin,lim,by calc
      η*a*M ≤ η*a*(1/(η*a)):=mul_le_mul_of_nonneg_left fl (mul_pos ep a0).le
      _ = 1:=by field_simp⟩
  have A:=one K k;have B:=one U u
  exact ⟨A.1,B.1,A.2.1,B.2.1,A.2.2.1,B.2.2.1,A.2.2.2.1,B.2.2.2.1,xx,A.2.2.2.2,B.2.2.2.2⟩

end YoungWu
end

-- HeckeZeroSaving
section
open Real
open scoped Classical
namespace YoungWu
open private polylog_loss from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part031HeckeSphereLattices

theorem hurwitz_hecke_zero_saving:
    ∃C:ℝ,0≤C ∧ ∀(p:ℕ) [Fact p.Prime] {K U:ℝ},(p:ℝ)^(31/100:ℝ)≤K→(p:ℝ)^(31/100:ℝ)≤U→
      let η:=(p:ℝ)^(-(1/2000):ℝ)
      let α:=η*K^2/p
      let β:=η*U^2/p
      η≤1/136→α*β≤η→‖hurwitzActualZeroMode p ⌈(5/2:ℝ)*p⌉₊ α β η-1‖≤C*(p:ℝ)^(-(1/5):ℝ):=by
  obtain ⟨H,h0,hw⟩:=hurwitz_hecke_true_zero
  obtain ⟨B,b0,loss⟩:=polylog_loss 1 (by norm_num:0<(1/10:ℝ))
  let c:ℝ:=3+log 3
  have c1:1≤c:=by dsimp [c];linarith only [log_nonneg (show 1≤(3:ℝ) by norm_num)]
  refine ⟨H*(c*B+2),by positivity [c1.trans' zero_le_one],?_⟩
  intro p _ K U k u η α β sm ab
  have pp:0<(p:ℝ):=Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have p1:1≤(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).one_le
  have ep:0<η:=rpow_pos_of_pos pp _
  have sc:=hurwitz_hecke_central_scale k u sm
  have raw:=hw p (Fact.out:p.Prime).pos sc.1 sc.2.1 ep sm ab sc.2.2.1 sc.2.2.2.1
  have eqn:(p:ℝ)*η=(p:ℝ)^(1-(1/2000):ℝ):=by dsimp only [η];rw [sub_eq_add_neg,rpow_add pp,rpow_one]
  have lw:3+log (3*(p:ℝ))≤c*B*(p:ℝ)^(1/10:ℝ):=by
    rw [log_mul (by norm_num) pp.ne']
    have q:=loss p1;rw [pow_one] at q
    calc
      _≤c*(1+log (p:ℝ)):=by dsimp only [c];nlinarith only [mul_nonneg (sub_nonneg.mpr c1) (log_nonneg p1)]
      _≤_:= (mul_le_mul_of_nonneg_left q (zero_le_one.trans c1)).trans_eq (by ring)
  have rad:(3+log (3*(p:ℝ)))/(p*η)≤c*B*(p:ℝ)^(-(1/5):ℝ):=by
    rw [eqn]
    calc
      _≤(c*B*(p:ℝ)^(1/10:ℝ))/(p:ℝ)^(1-1/2000:ℝ):=div_le_div_of_nonneg_right lw (by positivity)
      _=c*B*(p:ℝ)^(1/10-(1-1/2000):ℝ):=by rw [rpow_sub pp (1/10:ℝ) (1-1/2000:ℝ)];ring
      _≤_:=mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le p1 (by norm_num)) (by positivity [zero_le_one.trans c1])
  have coord (V:ℝ) (hv:(p:ℝ)^(31/100:ℝ)≤V):
      1/((p:ℝ)*(η*V^2/p))≤(p:ℝ)^(-(1/5):ℝ):=by
    have v:(p:ℝ)^(31/100:ℝ)*(p:ℝ)^(31/100:ℝ)≤V^2:=(mul_self_le_mul_self (by positivity) hv).trans_eq (sq V).symm
    have low:(p:ℝ)^(1/5:ℝ)≤η*V^2:=by
      apply le_trans _ (mul_le_mul_of_nonneg_left v ep.le)
      dsimp only [η];rw [←rpow_add pp,←rpow_add pp];exact rpow_le_rpow_of_exponent_le p1 (by norm_num)
    rw [show (p:ℝ)*(η*V^2/p)=η*V^2 by field_simp,rpow_neg pp.le,←one_div]
    exact one_div_le_one_div_of_le (by positivity) low
  apply raw.trans
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add rad (coord K k)) (coord U u)) h0).trans_eq (by ring)
end YoungWu
end

-- HeckeNarrowCost
section
open Real Finset MeasureTheory
open scoped Classical YoungWu.HurwitzOrbit
namespace YoungWu

set_option maxHeartbeats 700000 in
theorem hurwitz_narrow_cost {p H K V U P C D Z v:ℝ} (p1:1≤p) (q1:1≤P) (c0:0≤C) (d0:0≤D)
    (_z0:0≤Z) (k:p^(31/100:ℝ)≤K) (u:p^(31/100:ℝ)≤U) (hk:K≤H) (vu:U≤V)
    (var:v≤C*p^(-(1/10):ℝ)):
    let η:=p^(-(1/2000):ℝ)
    let ε:=p^(-(1/4000):ℝ)
    8*(Z*P^3)*(Z*P^3)/p+
      D*(P^6*(ε+1/H+1/K+1/U+1/V+sqrt v)+P^7*(P*η)/ε)≤
      (8*Z^2+D*(6+sqrt C))*P^8*ε:=by
  intro η ε
  have pp:0<p:=zero_lt_one.trans_le p1
  have pq:0<P:=zero_lt_one.trans_le q1
  have ep:0<ε:=rpow_pos_of_pos pp _
  have sc0:0≤ sqrt C:=sqrt_nonneg _
  have side {X:ℝ} (x:p^(31/100:ℝ)≤X):1/X≤ε:=by
    calc
      _≤1/p^(31/100:ℝ):=one_div_le_one_div_of_le (by positivity) x
      _=p^(-(31/100):ℝ):=by rw [rpow_neg pp.le,one_div]
      _≤_:=rpow_le_rpow_of_exponent_le p1 (by norm_num)
  have er:1/p≤ε:=by
    rw [show 1/p=p^(-(1:ℝ)) by rw [rpow_neg pp.le,rpow_one,one_div]]
    exact rpow_le_rpow_of_exponent_le p1 (by norm_num)
  have ve:sqrt v≤ sqrt C*ε:=by
    calc
      _≤ sqrt (C*p^(-(1/10):ℝ)):=sqrt_le_sqrt var
      _=sqrt C*p^(-(1/20):ℝ):=by rw [sqrt_mul c0,sqrt_eq_rpow (p^(-(1/10):ℝ)),←rpow_mul pp.le];norm_num
      _≤_:=mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le p1 (by norm_num)) sc0
  have e2:η=ε*ε:=by dsimp only [ε,η];rw [←rpow_add pp];norm_num
  have v6v8:P^6≤P^8:=pow_le_pow_right₀ q1 (by decide)
  have term:ε+1/H+1/K+1/U+1/V+sqrt v≤(5+sqrt C)*ε:=by
    linarith only [side (k.trans hk),side k,side u,side (u.trans vu),ve]
  have a:8*(Z*P^3)*(Z*P^3)/p≤8*Z^2*P^8*ε:=by
    calc
      _=8*Z^2*P^6*(1/p):=by ring
      _≤_:=by gcongr
  have b:P^6*(ε+1/H+1/K+1/U+1/V+sqrt v)≤P^8*((5+sqrt C)*ε):=
    mul_le_mul v6v8 term (by
      have hp:0<H:=(rpow_pos_of_pos pp _).trans_le (k.trans hk)
      have kp:0<K:=(rpow_pos_of_pos pp _).trans_le k
      have up:0<U:=(rpow_pos_of_pos pp _).trans_le u
      have vp:0<V:=up.trans_le vu
      positivity) (by positivity)
  have c:P^7*(P*η)/ε=P^8*ε:=by rw [e2];field_simp
  rw [c]
  calc
    _ ≤ 8*Z^2*P^8*ε+D*(P^8*((5+sqrt C)*ε)+P^8*ε):=add_le_add a (mul_le_mul_of_nonneg_left (add_le_add b le_rfl) d0)
    _ = (8*Z^2+D*(6+sqrt C))*P^8*ε:=by ring

set_option maxHeartbeats 700000 in
theorem hurwitz_narrow_radial_power (j:ℕ) (p:ℕ):
    (16*(1+log (p:ℝ))^(2*j))^8=(16:ℝ)^8*(1+log (p:ℝ))^(16*j):=by
  rw [mul_pow,←pow_mul,show 2*j*8=16*j by omega]

end YoungWu
end

-- HeckeTailAxis
section
open Complex Set Filter
open scoped ContDiff Topology
namespace YoungWu
open private partial_smooth from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part023HeckeParameterProfile

noncomputable def hurwitzHeckeAxisShape (swap:Bool) (a:HurwitzHeckeOverlapParams) (x:ℝ) : ℂ :=
  hurwitzHeckeOverlapProfile hurwitzHeckeTensorCut ((a.1, if swap then a.2.1 else x, if swap then x else a.2.1),a.2.2)

private theorem shape_smooth (swap:Bool) :
    ContDiff ℝ ∞ (fun v : HurwitzHeckeOverlapParams×ℝ=>hurwitzHeckeAxisShape swap v.1 v.2) := by
  have hd:=hurwitz_hecke_overlap_profile_smooth _ hurwitz_hecke_tensor_smooth
  cases swap <;> simp [hurwitzHeckeAxisShape] <;>
    exact hd.comp (by fun_prop)

private theorem shape_van {α β η:ℝ} (ap:0<α) (bp:0<β) (ep:0<η) (small:η≤1/136) (ab:α*β≤η)
    (swap:Bool) (v z t:ℝ) (dp:0<1+η*z) (bad:4 < |t|) :
    hurwitzHeckeAxisShape swap ((α*β,α*β/η,η),v,z) t=0 := by
  let x:=if swap then v else t
  let y:=if swap then t else v
  let A:=hurwitzMatrixChart (β*y,1+η*z) (α*x)
  have eqn:=hurwitz_hecke_true_overlap_profile ap bp ep small ab x y z dp
  have zero : hurwitzRealOverlap α β η A=0 := by
    by_contra n
    have w:=hurwitz_overlap_support ap bp ep (by linarith) ab n
    have xx : |α*x|≤4*α := by
      have u:=w.upper;dsimp only [A] at u;rw [hurwitz_matrix_chart_basic _ _ _ dp.ne'] at u
      exact u
    have yy : |β*y|≤4*β := by
      have u:=w.lower;dsimp only [A] at u;rw [hurwitz_matrix_chart_basic _ _ _ dp.ne'] at u
      exact u
    rw [abs_mul,abs_of_pos ap] at xx
    rw [abs_mul,abs_of_pos bp] at yy
    cases swap
    · change α*|t|≤4*α at xx;nlinarith [mul_pos ap (sub_pos.mpr bad)]
    · change β*|t|≤4*β at yy;nlinarith [mul_pos bp (sub_pos.mpr bad)]
  change (hurwitzRealOverlap α β η A:ℂ)=_ at eqn
  rw [zero,Complex.ofReal_zero] at eqn
  have pn : (((Real.pi^2/6)/(α*β*η):ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (by positivity)
  exact (mul_eq_zero.mp eqn.symm).resolve_left pn

set_option maxHeartbeats 1000000 in

theorem hurwitz_hecke_tail_derivatives (j:ℕ) (swap:Bool) :
    ∃ B:ℝ, 0≤B ∧ ∀{α β η:ℝ},0<α→0<β→0<η→η≤1/136→α*β≤η→
      ∀ v z:ℝ, |v|≤4 → |z|≤17 → 0<1+η*z →
      let f:=hurwitzHeckeAxisShape swap ((α*β,α*β/η,η),v,z)
      ContDiff ℝ ∞ f ∧ (∀ t:ℝ, 4 < |t| → f t=0) ∧ ∀x:ℝ,‖iteratedDeriv j f x‖≤B := by
  let S : Set (HurwitzHeckeOverlapParams × ℝ) := Icc (((0,0,0),-4,-17),-5) (((1,1,1),4,17),5)
  let Φ:=fun v : HurwitzHeckeOverlapParams × ℝ => hurwitzHeckeAxisShape swap v.1 v.2
  have hd : ContDiff ℝ ∞ Φ := shape_smooth swap
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact S).exists_bound_of_continuousOn
    (partial_smooth Φ hd j).continuous.continuousOn
  refine ⟨max C 0,le_max_right ..,?_⟩
  intro α β η ap bp ep sm ab v z vb zb dp f
  have zero:=shape_van ap bp ep sm ab swap v z
  have Cdf : ContDiff ℝ ∞ (fun t : ℝ => Φ (((α*β,α*β/η,η),v,z),t)) := hd.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨Cdf,fun t h=>zero t dp h,?_⟩
  intro x
  by_cases small:|x|≤5
  · have m : ((((α*β,α*β/η,η),v,z),x):HurwitzHeckeOverlapParams×ℝ)∈S := by
      have vh:=abs_le.mp vb;have zh:=abs_le.mp zb;have xh:=abs_le.mp small
      exact ⟨⟨⟨⟨by positivity,by positivity,ep.le⟩,vh.1,zh.1⟩,xh.1⟩,
        ⟨⟨⟨by linarith,(div_le_one ep).mpr ab,by linarith⟩,vh.2,zh.2⟩,xh.2⟩⟩
    exact (hC _ m).trans (le_max_left ..)
  · have xb : 4 < |x| := by linarith [lt_of_not_ge small]
    have ev : f =ᶠ[𝓝 x] (fun _ : ℝ => (0:ℂ)) := by
      filter_upwards [(isOpen_lt (continuous_const (y:=(4:ℝ))) continuous_abs).mem_nhds xb] with t ht using zero t dp ht
    rw [ev.iteratedDeriv_eq j];simp

end YoungWu
end

-- HeckeTrueFourierTail
section
open Complex Finset
open scoped ContDiff
namespace YoungWu
open private interval_mem from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part043HeckeCongruenceSlice


private theorem axis_floor (p:ℕ) (σ:ℝ) (hp:0≤σ) :
    hurwitzHeckeOffInterval p σ = Icc (-(⌊4*σ*p⌋₊:ℤ)) (⌊4*σ*p⌋₊:ℤ) := by
  simp only [hurwitzHeckeOffInterval,Int.ceil_neg,Int.natCast_floor_eq_floor (by positivity : 0≤4*σ*p)]

private theorem physical_row {p q:ℕ} [NeZero q] (pp:0<p)
    (j:ℕ) (swap:Bool) (C:ℝ) (h:∀{α β η:ℝ},0<α→0<β→0<η→η≤1/136→α*β≤η→
      ∀ v z:ℝ, |v|≤4 → |z|≤17 → 0<1+η*z →
      let f:=hurwitzHeckeAxisShape swap ((α*β,α*β/η,η),v,z)
      ContDiff ℝ ∞ f ∧ (∀t:ℝ,4 < |t|→f t=0) ∧ ∀ x:ℝ,‖iteratedDeriv j f x‖≤C)
    {α β η:ℝ} (ap:0<α) (bp:0<β) (ep:0<η) (small:η≤1/136) (ab:α*β≤η)
    (r s:ZMod q) (m:ℤ) (mi:(m:ZMod q)=if swap then s else r) (hm:2*|(m:ℝ)|≤q)
    (win:|((q:ℝ)/p-1)/η|≤17) :
    let σ:= if swap then β else α
    let δ:= if swap then α else β
    let N:=⌊4*σ*p⌋₊
    let U:=hurwitzHeckeOffInterval p δ
    let L:ℝ:=(Real.pi^2/6)/(α*β*η)
    (4*|(m:ℝ)|/q)^j*‖hurwitzPhysicalDFT p q α β η r s‖ ≤
      (U.card:ℝ)*L*((2*(N:ℝ)+j+1)*C*((σ*p)⁻¹)^j)/(q:ℝ)^2 := by
  intro σ δ N U L
  have sp : 0<σ := by cases swap <;> assumption
  have dp : 0<δ := by cases swap <;> assumption
  have pr : 0<(p:ℝ) := by exact_mod_cast pp
  have qr : 0<(q:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  let z0:=((q:ℝ)/p-1)/η
  have ez : 1+η*z0=(q:ℝ)/p := by dsimp only [z0];field_simp;ring
  have pos : 0<1+η*z0 := ez ▸ div_pos qr pr
  let v:=fun b:ℤ=>(b:ℝ)/(δ*p)
  let f:=fun b:ℤ=>hurwitzHeckeAxisShape swap ((α*β,α*β/η,η),v b,z0)
  let mesh:=(σ*p)⁻¹
  let W:=hurwitzHeckeSliceWeight (fun g=>(hurwitzRealOverlap α β η g:ℂ)) p q
  have vv (b:ℤ) (hb:b∈U) : |v b|≤4 := by
    rw [show |v b|=|(b:ℝ)|/(δ*p) by simp [v,abs_div,abs_of_pos (mul_pos dp pr)],div_le_iff₀ (mul_pos dp pr)]
    exact ((interval_mem ..).mp hb).trans_eq (by ring)
  have hf (b:ℤ) (hb:b∈U) := h ap bp ep small ab (v b) z0 (vv b hb) win pos
  have eqn (b:ℤ) (_hb:b∈U) (a:ℤ) : W (hurwitzHeckeAxisPair swap a b)=(L:ℂ)*f b (mesh*a) := by
    let x:=if swap then v b else mesh*a
    let y:=if swap then mesh*a else v b
    have ex:=hurwitz_hecke_true_overlap_profile ap bp ep small ab x y z0 pos
    rw [ez] at ex
    have xa : α*x=((hurwitzHeckeAxisPair swap a b).1:ℝ)/p := by
      cases swap <;> dsimp [x,v,mesh,δ,σ,hurwitzHeckeAxisPair] <;> field_simp
    have ya : β*y=((hurwitzHeckeAxisPair swap a b).2:ℝ)/p := by
      cases swap <;> dsimp [y,v,mesh,δ,σ,hurwitzHeckeAxisPair] <;> field_simp
    rw [xa,ya] at ex; exact ex
  have supp (b:ℤ) (hb:b∈U) (a:ℤ) (ha:a∉Icc (-(N:ℤ)) N) : f b (mesh*a)=0 := by
    apply (hf b hb).2.1
    apply lt_of_not_ge
    intro hh
    have hσ : 0<σ*p := mul_pos sp pr
    have mem : a∈hurwitzHeckeOffInterval p σ := by
      apply (interval_mem ..).mpr
      dsimp only [mesh] at hh
      rw [abs_mul,abs_of_pos (inv_pos.mpr hσ),←div_eq_inv_mul,div_le_iff₀ hσ] at hh
      exact hh.trans_eq (by ring)
    exact ha (axis_floor p σ sp.le ▸ mem)
  have bnd:=hurwitz_hecke_two_sampled_axes swap r s U N j W f mesh C (L:ℂ) m mi hm eqn
    (fun b hb=>(hf b hb).1) supp (fun b hb=>(hf b hb).2.2)
  have setEq : (if swap then U ×ˢ Icc (-(N:ℤ)) N else Icc (-(N:ℤ)) N ×ˢ U) =
      hurwitzHeckeOffBox p α β := by
    rw [←axis_floor p σ sp.le]
    cases swap <;> rfl
  change _*‖hurwitzHeckeDoubleDft (hurwitzHeckeResidueWeight _ W) r s‖≤_ at bnd
  rw [setEq,Complex.norm_real,Real.norm_of_nonneg (show 0≤L by dsimp only [L];positivity),abs_of_pos (show 0 < mesh by dsimp only [mesh];positivity)] at bnd
  unfold hurwitzPhysicalDFT
  rw [norm_div,norm_pow,Complex.norm_natCast,←mul_div_assoc]
  exact div_le_div_of_nonneg_right bnd (by positivity)

private theorem dft_outside {p q:ℕ} [NeZero q] (pp:0<p) {α β η:ℝ}
    (ap:0<α) (bp:0<β) (ep:0<η) (sm:η≤1/136) (ab:α*β≤η)
    (bad:17 < |((q:ℝ)/p-1)/η|) (r s:ZMod q) : hurwitzPhysicalDFT p q α β η r s=0 := by
  have pos:(0:ℝ)<p:=by exact_mod_cast pp
  have qp:(0:ℝ)<q:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have van (v:ℤ×ℤ) : hurwitzHeckeSliceWeight (fun g=>(hurwitzRealOverlap α β η g:ℂ)) p q v=0 := by
    have e := hurwitz_hecke_true_overlap_profile ap bp ep sm ab ((v.1:ℝ)/(α*p)) ((v.2:ℝ)/(β*p)) (((q:ℝ)/p-1)/η)
    have eqn : 1+η*(((q:ℝ)/p-1)/η)=(q:ℝ)/p := by field_simp;ring
    have v0:=hurwitz_hecke_overlap_profile_support hurwitzHeckeTensorCut ((α*β,α*β/η,η),(v.1:ℝ)/(α*p),(v.2:ℝ)/(β*p))
      (((q:ℝ)/p-1)/η) (fun t=>bad.not_ge (abs_le.mpr t))
    rw [eqn,show α*((v.1:ℝ)/(α*p))=(v.1:ℝ)/p by field_simp,
      show β*((v.2:ℝ)/(β*p))=(v.2:ℝ)/p by field_simp,v0,mul_zero] at e
    exact e (div_pos qp pos)
  unfold hurwitzPhysicalDFT;rw [hurwitz_hecke_dft_integer_char]
  simp [van]

set_option maxHeartbeats 650000 in

theorem hurwitz_hecke_true_fourier_tail (j:ℕ) (swap:Bool) :
    ∃ D:ℝ,0≤D ∧ ∀ (p q:ℕ) [NeZero q],0<p → ∀ {α β η T:ℝ},
      0<α→0<β→0<η→η≤1/136→α*β≤η→1≤α*p→1≤β*p→0≤T→
      ∀(r s:ZMod q) (m:ℤ), (m:ZMod q)=(if swap then s else r)→
      2*|(m:ℝ)|≤q → T≤(if swap then β else α)*|(m:ℝ)| →
      T^j*‖hurwitzPhysicalDFT p q α β η r s‖ ≤ D/η := by
  obtain ⟨C,c0,derivs⟩:=hurwitz_hecke_tail_derivatives j swap
  let D:ℝ:=36*(9+j)*(Real.pi^2/6)*C
  refine ⟨D,by dsimp only [D];positivity,?_⟩
  intro p q _ pp α β η T ap bp ep sm ab aw bw tp r s m ident hm large
  by_cases near : |((q:ℝ)/p-1)/η|≤17
  · let σ:=if swap then β else α
    let δ:=if swap then α else β
    let U:=hurwitzHeckeOffInterval p δ
    let N:=⌊4*σ*p⌋₊
    let L:ℝ:=(Real.pi^2/6)/(α*β*η)
    let V:=‖hurwitzPhysicalDFT p q α β η r s‖
    let Y:=4*|(m:ℝ)|/q
    have pr:(0:ℝ)<p:=by exact_mod_cast pp
    have qr:(0:ℝ)<q:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    have sp:0<σ := by cases swap <;> assumption
    have dp:0<δ := by cases swap <;> assumption
    have sw:1≤σ*p := by cases swap <;> assumption
    have dw:1≤δ*p := by cases swap <;> assumption
    have pair : σ*δ=α*β := by cases swap; rfl; exact mul_comm ..
    have num:σ*δ≠0 := by positivity
    have prices:=physical_row pp j swap C derivs ap bp ep sm ab r s m ident hm near
    change Y^j*V ≤ (U.card:ℝ)*L*((2*(N:ℝ)+j+1)*C*((σ*p)⁻¹)^j)/(q:ℝ)^2 at prices
    have qs : (p:ℝ)/2≤q ∧ (q:ℝ)≤2*p := by
      rw [abs_div,abs_of_pos ep,div_le_iff₀ ep,abs_le] at near
      have lo : 1/2 ≤ (q:ℝ)/p := by linarith only [near.1,sm]
      have hi : (q:ℝ)/p ≤ 2 := by linarith only [near.2,sm]
      exact ⟨by linarith only [(le_div_iff₀ pr).mp lo],(div_le_iff₀ pr).mp hi⟩
    have yt : T≤(σ*p)*Y := by
      apply large.trans
      dsimp only [Y]
      rw [←mul_div_assoc,le_div_iff₀ qr]
      nlinarith only [mul_le_mul_of_nonneg_left qs.2 (mul_nonneg sp.le (abs_nonneg (m:ℝ))),
        mul_nonneg (mul_nonneg sp.le pr.le) (abs_nonneg (m:ℝ))]
    have cU: (U.card:ℝ)≤9*δ*p := side_card p dw
    have Nbd:2*(N:ℝ)+j+1≤(9+(j:ℝ))*(σ*p) := by
      have n0 : (N:ℝ)≤4*σ*p := Nat.floor_le (by positivity)
      nlinarith only [n0,sw,mul_nonneg (Nat.cast_nonneg j : (0:ℝ)≤j) (sub_nonneg.mpr sw)]
    have bound : (U.card:ℝ)*L*((2*(N:ℝ)+j+1)*C)/(q:ℝ)^2 ≤ D/η := by
      apply (div_le_iff₀ (sq_pos_of_pos qr)).mpr
      calc
        _ ≤ (9*δ*p)*L*((9+j)*(σ*p)*C) := by
          have l0:0≤L := by dsimp [L];positivity
          gcongr
        _ = (D/η)*((p:ℝ)/2)^2 := by
          dsimp only [D,L];rw [←pair];field_simp [sp.ne',dp.ne',ep.ne'];ring
        _ ≤ _ := by
          have d0:0≤D/η := by dsimp [D];positivity
          exact mul_le_mul_of_nonneg_left (sq_le_sq₀ (by positivity) qr.le |>.mpr qs.1) d0
    change T^j*V ≤ _
    have vp:0≤V := norm_nonneg _
    calc
      _ ≤ ((σ*p)*Y)^j*V := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ tp yt j) vp
      _ = (σ*p)^j*(Y^j*V) := by rw [mul_pow];ring
      _ ≤ (σ*p)^j*((U.card:ℝ)*L*((2*(N:ℝ)+j+1)*C*((σ*p)⁻¹)^j)/(q:ℝ)^2) :=
        mul_le_mul_of_nonneg_left prices (by positivity)
      _ = (U.card:ℝ)*L*((2*(N:ℝ)+j+1)*C)/(q:ℝ)^2 := by
        have can : (σ*p)^j*((σ*p)⁻¹)^j=1 := by
          rw [←mul_pow,mul_inv_cancel₀ (by positivity : σ*(p:ℝ)≠0),one_pow]
        calc
          _ = ((σ*p)^j*((σ*p)⁻¹)^j)*((U.card:ℝ)*L*((2*(N:ℝ)+j+1)*C)/(q:ℝ)^2) := by ring
          _ = _ := by rw [can,one_mul]
      _ ≤ _ := bound
  · rw [dft_outside pp ap bp ep sm ab (lt_of_not_ge near),norm_zero,mul_zero]
    dsimp only [D];positivity

end YoungWu
end

-- HeckeSingularAxisCost
section
open Real Matrix MeasureTheory Finset
open scoped Classical ENNReal
namespace YoungWu
open scoped HurwitzOrbit

private theorem cutoff_cap:∃B:ℝ,0≤B ∧ ∀x,hurwitzUnitCutoff x≤B:=by
  obtain ⟨K,h⟩:=(isCompact_Icc (a:=(-1:ℝ)) (b:=1)).exists_bound_of_continuousOn hurwitz_unit_cutoff.1.continuous.continuousOn
  refine ⟨max K 0,le_max_right ..,fun x=>?_⟩
  by_cases inside:x∈Set.Icc (-1:ℝ) 1
  · exact (le_abs_self _).trans ((h x inside).trans (le_max_left ..))
  · have van:=hurwitz_unit_cutoff.2.2.1 x (le_of_not_ge (fun q=>inside (abs_le.mp q)))
    rw [van];exact le_max_right ..

theorem hurwitz_hecke_true_kernel_cap:∃C:ℝ,0≤C ∧ ∀{α β η:ℝ},0<α→0<β→0<η→η≤1/2→α*β≤η→
    ∀g:HurwitzRealSL,hurwitzPositiveBump α β η g≤ENNReal.ofReal (C/(α*β*η)):=by
  obtain ⟨B,b0,bd⟩:=cutoff_cap
  refine ⟨(π^2/6)*2*B^3,by positivity,?_⟩
  intro α β η ap bp ep eh ab g
  have pos:0<α*β*η:=by positivity
  apply ENNReal.ofReal_le_ofReal
  by_cases hz:hurwitzRealBump α β η g=0
  · rw [hz];positivity
  have d: g 1 1≤2:=by have h:=(abs_le.mp (hurwitz_real_bump_support ap bp ep eh ab hz).2.2.2).2;linarith
  unfold hurwitzRealBump hurwitzHeckeChartBump
  calc
    _≤(π^2/6)/(α*β*η)*2*B*B*B:=by
      gcongr <;> first | exact bd _ | exact hurwitz_unit_cutoff.2.1 _
    _=_:=by ring

theorem hurwitz_hecke_true_singular_axis:∃C:ℝ,0≤C ∧ ∀(p:ℕ) [Fact p.Prime] {α β η:ℝ},
    0<α→0<β→0<η→η≤1/2→α*β≤η→
    ‖∑y∈(hurwitzHeckeOffInterval p β).erase 0,hurwitzHeckeSliceWeight
      (fun g=>(hurwitzRealOverlap α β η g:ℂ)) p p (0,y)‖/((p:ℝ)+1)^2≤C/(p*α*η):=by
  obtain ⟨C,c0,cap⟩:=hurwitz_hecke_true_kernel_cap
  refine ⟨8*C,by positivity,?_⟩
  intro p _ α β η ap bp ep eh ab
  let S:=(hurwitzHeckeOffInterval p β).erase 0
  let F:=fun g=>(hurwitzRealOverlap α β η g:ℂ)
  let K:=C/(α*β*η)
  have pp:0<(p:ℝ):=Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have k0:0≤K:=by dsimp [K];positivity
  have bound:∀g,‖F g‖≤K:=hurwitz_hecke_autocorrelation_cap
    ((hurwitz_real_bump_continuous ..).measurable.ennreal_ofReal)
    (hurwitz_real_bump_lmass ap bp ep eh ab) k0 (cap ap bp ep eh ab)
  have hn:‖∑y∈S,hurwitzHeckeSliceWeight F p p (0,y)‖≤8*β*p*K:=calc
    _≤∑_y∈S,K:=(norm_sum_le ..).trans (sum_le_sum (fun y _=>bound _))
    _= (2*(⌊4*β*p⌋₊:ℝ))*K:=by rw [sum_const,nsmul_eq_mul,show S.card=2*⌊4*β*p⌋₊ from hurwitz_hecke_axis_card p bp.le];push_cast;rfl
    _≤_:=mul_le_mul_of_nonneg_right (by linarith only [Nat.floor_le (show 0≤4*β*(p:ℝ) by positivity)]) k0
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _≤(8*β*p*K)*(p*α*η):=mul_le_mul_of_nonneg_right hn (by positivity)
    _=(8*C)*(p:ℝ)^2:=by dsimp only [K];field_simp
    _≤_:=mul_le_mul_of_nonneg_left (by nlinarith only [pp] : (p:ℝ)^2≤(p+1)^2) (by positivity)

end YoungWu
end
