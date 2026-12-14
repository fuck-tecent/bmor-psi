import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part030RadialMellinPair
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part015OppositeHaarChord
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part028RadialFarVariation
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.HypMeasure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part002EstermannDual
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part031HeckeSphereLattices

-- SignedProfileDerivative
section
open Complex Real MeasureTheory Set Filter
open scoped Topology ComplexConjugate
namespace YoungWu

theorem hurwitz_signed_profile_conj (s:Bool) {y:ℝ} (yp:0<y) :
    conj (hurwitzNormalizedSignedProfile s y)=hurwitzNormalizedSignedProfile s y :=by
  cases s <;> simp [hurwitzNormalizedSignedProfile,hurwitzNormalizedParityProfile,hurwitz_radial_integral_real _ yp,map_ofNat]

private theorem parity_derivative (κ:ℕ) {σ:ℝ} (sp:1/2<σ) (sl:σ<1) :
    ∃ C:ℝ,0≤C ∧ ∀{y:ℝ},0<y→DifferentiableAt ℝ (hurwitzNormalizedParityProfile κ) y ∧
      ‖hurwitzNormalizedParityProfile κ y‖≤C*y^(-σ) ∧
      ‖(y:ℂ)*deriv (hurwitzNormalizedParityProfile κ) y‖≤C*y^(-σ) :=by
  let x:ℝ:=σ-1/2
  let q:ℂ:= -(1/2)
  let A:=hurwitzRadialIntegral κ
  obtain ⟨C,c0,E⟩:=hurwitz_radial_positive_envelope κ (x:=x) (by dsimp [x];linarith) (by dsimp [x];linarith)
  obtain ⟨_,_,dr⟩:=hurwitz_radial_near_derivative κ (by norm_num : (0:ℝ)<1/4) (by norm_num)
  have eq {y:ℝ} (yp:0<y) : hurwitzNormalizedParityProfile κ y=A y*(y:ℂ)^q :=by
    have cp : (y:ℂ)^q=((Real.sqrt y:ℂ))⁻¹:=by
      dsimp only [q];rw [Complex.cpow_neg];congr 1
      rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow yp.le];norm_num
    rw [cp,hurwitzNormalizedParityProfile,div_eq_mul_inv]
  refine ⟨2*C,by linarith,fun {y} yp=>?_⟩
  have hA:DifferentiableAt ℝ A y:=(dr yp).1
  have hd:=(hA.hasDerivAt.fun_mul (hasDerivAt_ofReal_cpow_const yp.ne' (show q≠0 by norm_num [q]))).congr_of_eventuallyEq
    ((eventually_gt_nhds yp).mono (fun _ hp=>eq hp))
  have nz:(y:ℂ)≠0:=Complex.ofReal_ne_zero.mpr yp.ne'
  have sy : (y:ℂ)*(y:ℂ)^(q-1)=(y:ℂ)^q:=by
    calc
      _=(y:ℂ)^(1:ℂ)*(y:ℂ)^(q-1):=by rw [Complex.cpow_one]
      _=_:=by rw [←Complex.cpow_add _ _ nz];congr 1;ring
  have der : (y:ℂ)*deriv (hurwitzNormalizedParityProfile κ) y=
      ((y:ℂ)*deriv A y+A y*q)*(y:ℂ)^q :=by
    rw [hd.deriv];linear_combination A y*q*sy
  have n : ‖(y:ℂ)^q‖=y^(-(1/2):ℝ):=by rw [Complex.norm_cpow_eq_rpow_re_of_pos yp];norm_num [q]
  have prod : y^(-x)*y^(-(1/2):ℝ)=y^(-σ):=by rw [←Real.rpow_add yp];congr 1;dsimp only [x];ring
  have y0:=Real.rpow_nonneg yp.le (-x)
  have hn:‖q‖≤1:=by norm_num [q,norm_div]
  have upper:‖(y:ℂ)*deriv A y+A y*q‖≤2*C*y^(-x):=by
    apply (norm_add_le ..).trans;rw [norm_mul (A y) q]
    have j:=mul_le_mul (E yp).1 hn (norm_nonneg _) (mul_nonneg c0 y0)
    change ‖(y:ℂ)*deriv (hurwitzRadialIntegral κ) y‖+‖hurwitzRadialIntegral κ y‖*‖q‖≤_
    linarith only [(E yp).2,j]
  refine ⟨hd.differentiableAt,?_,?_⟩
  · rw [eq yp,norm_mul,n,←prod,←mul_assoc]
    exact mul_le_mul_of_nonneg_right ((E yp).1.trans (mul_le_mul_of_nonneg_right (by linarith) y0)) (Real.rpow_nonneg yp.le _)
  · rw [der,norm_mul,n,←prod,←mul_assoc]
    exact mul_le_mul_of_nonneg_right upper (Real.rpow_nonneg yp.le _)

theorem hurwitz_signed_profile_derivative {σ:ℝ} (sp:1/2<σ) (sl:σ<1) :
    ∃C:ℝ,0≤C ∧ ∀(s:Bool) {y:ℝ},0<y→DifferentiableAt ℝ (hurwitzNormalizedSignedProfile s) y ∧
      ‖hurwitzNormalizedSignedProfile s y‖≤C*y^(-σ) ∧
      ‖(y:ℂ)*deriv (hurwitzNormalizedSignedProfile s) y‖≤C*y^(-σ) :=by
  obtain ⟨C,c0,H⟩:=parity_derivative 0 sp sl
  obtain ⟨D,d0,G⟩:=parity_derivative 1 sp sl
  refine ⟨(C+D)/2,by positivity,fun s {y} yp=>?_⟩
  let e:ℂ:=if s then -1 else 1
  have en:‖e‖=1:=by cases s <;> simp [e]
  have h:=(H yp).1.hasDerivAt.fun_add ((G yp).1.hasDerivAt.const_mul e)
  have hd:=h.div_const 2
  have cn (a b:ℂ) (ha:‖a‖≤C*y^(-σ)) (hb:‖b‖≤D*y^(-σ)) :
      ‖(a+e*b)/2‖≤(C+D)/2*y^(-σ) :=by
    rw [norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    apply (norm_add_le ..).trans;rw [norm_mul,en,one_mul];linarith [add_le_add ha hb]
  refine ⟨hd.differentiableAt,cn _ _ (H yp).2.1 (G yp).2.1,?_⟩
  change ‖(y:ℂ)*deriv (fun w:ℝ=>(hurwitzNormalizedParityProfile 0 w+e*hurwitzNormalizedParityProfile 1 w)/2) y‖≤_
  rw [hd.deriv,show (y:ℂ)*((deriv (hurwitzNormalizedParityProfile 0) y+e*deriv (hurwitzNormalizedParityProfile 1) y)/2)=
    ((y:ℂ)*deriv (hurwitzNormalizedParityProfile 0) y+e*((y:ℂ)*deriv (hurwitzNormalizedParityProfile 1) y))/2 by ring]
  exact cn _ _ (H yp).2.2 (G yp).2.2

end YoungWu
end

-- OppositeHaarRadial
section
open Real MeasureTheory Set
open scoped Classical
namespace YoungWu

noncomputable def hurwitzWeightedOrbitChord (T x h a b:ℝ) (g:ℝ→ℂ):ℂ :=
  (∑n∈Finset.Ioc ⌊T*x*a+h⌋₊ ⌊T*x*b+h⌋₊,g (((n:ℝ)-h)/(T*x))*((n.totient:ℂ)/n))/((T*x:ℝ):ℂ)

theorem hurwitz_weighted_orbit_chord {K T x h a b M:ℝ} (k1:1≤K) (large:2*K^2≤T)
    (x0:1/K≤x) (x1:x≤K) (a0:1/K≤a) (ab:a≤b) (b1:b≤K) (shear:|h|≤K^2/T)
    (g:ℝ→ℂ) (test:∀v∈Set.Icc a b,DifferentiableAt ℝ g v ∧ ‖g v‖≤M ∧ ‖deriv g v‖≤M):
    ‖hurwitzWeightedOrbitChord T x h a b g-((6/π^2:ℝ):ℂ)*(∫w in a..b,g w)‖≤
      (3+log (2*T*K^2))*(2*M+M*(b-a))/(T*x):=by
  have kp:=zero_lt_one.trans_le k1
  have tp:0<T:=(by positivity:0<2*K^2).trans_le large
  have xp:0<x:=(by positivity:0<1/K).trans_le x0
  let k:=T*x
  let I:=fun y:ℝ=>(y-h)/k
  let F:=fun y:ℝ=>g (I y)
  let u:=k*a+h;let v:=k*b+h
  have k0:0<k:=mul_pos tp xp
  have ua:I u=a:=by dsimp only [I,u];field_simp;ring
  have vb:I v=b:=by dsimp only [I,v];field_simp;ring
  have uv:u≤v:=add_le_add (mul_le_mul_of_nonneg_left ab k0.le) le_rfl
  have uvscope:=hurwitz_primitive_orbit_chord_box k1 large x0 x1 a0 ab b1 shear
  have m0:0≤M:=(norm_nonneg _).trans (test a ⟨le_rfl,ab⟩).2.1
  have inv (z:ℝ) (hz:z∈Set.Icc u v):I z∈Set.Icc a b:=by
    constructor
    · change a≤(z-h)/k;rw [le_div_iff₀ k0];dsimp only [u,v] at hz;linarith only [hz.1,mul_comm k a]
    · change (z-h)/k≤b;rw [div_le_iff₀ k0];dsimp only [u,v] at hz;linarith only [hz.2,mul_comm k b]
  have chain (z:ℝ) (hz:z∈Set.Icc u v):HasDerivAt F ((k⁻¹:ℝ) • deriv g (I z)) z:=by
    have id : HasDerivAt I k⁻¹ z:=by simpa only [I,one_div,sub_zero,id_eq] using! ((hasDerivAt_id z).sub_const h).div_const k
    exact (test _ (inv z hz)).1.hasDerivAt.scomp z id
  have reduced:=hurwitz_smooth_primitive_orbit uvscope.1 uv F (fun z hz=>(chain z hz).differentiableAt) (M:=M/k) (by
    intro z hz;rw [(chain z hz).deriv,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr k0),div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (test _ (inv z hz)).2.2 (inv_pos.mpr k0).le)
  have integ:(∫y in u..v,F y)=((k:ℝ):ℂ)*(∫w in a..b,g w):=by
    rw [←Complex.real_smul]
    change (∫y in k*a+h..k*b+h,F y)=_
    rw [← intervalIntegral.smul_integral_comp_mul_add F k h]
    apply congrArg (fun z:ℂ=>k • z);apply intervalIntegral.integral_congr;intro w _
    change g ((k*w+h-h)/k)=g w
    congr 1;field_simp;ring
  have q:=test a ⟨le_rfl,ab⟩;have q':=test b ⟨ab,le_rfl⟩
  have vl:3+log v≤3+log (2*T*K^2):=by linarith only [log_le_log (zero_lt_one.trans_le (uvscope.1.trans uv)) uvscope.2.1]
  have v0:0≤3+log (2*T*K^2):=by linarith only [log_nonneg (uvscope.1.trans (uv.trans uvscope.2.1))]
  have factor:M/k*(v-u)=M*(b-a):=by dsimp only [u,v];field_simp;ring
  change ‖((∑n∈Finset.Ioc ⌊u⌋₊ ⌊v⌋₊,F n*((n.totient:ℂ)/n))/(k:ℂ))-((6/π^2:ℝ):ℂ)*_‖≤_ / k
  rw [show _/(k:ℂ)-((6/π^2:ℝ):ℂ)*(∫w in a..b,g w)=
    ((∑n∈Finset.Ioc ⌊u⌋₊ ⌊v⌋₊,F n*((n.totient:ℂ)/n))-((6/π^2:ℝ):ℂ)*(∫y in u..v,F y))/(k:ℂ) by
      rw [integ];field_simp [Complex.ofReal_ne_zero.mpr k0.ne']]
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos k0]
  apply div_le_div_of_nonneg_right (reduced.trans _) k0.le
  dsimp only [F];rw [ua,vb,factor]
  exact mul_le_mul vl (by linarith only [q.2.1,q'.2.1]) (by positivity) v0

theorem hurwitz_physical_radial_orbit_chord_uniform :
    ∃D:ℝ,0≤D ∧ ∀K:ℝ,1≤K →
    ∃C:ℝ,0≤C ∧ C≤D*K^5 ∧ ∀ {T x y h a b:ℝ},2*K^2≤T→1/K≤x→x≤K→1/K≤y→
      1/K≤a→a≤b→b≤K→|h|≤K^2/T→∀s:Bool,
    let g:=fun w:ℝ=>hurwitzNormalizedSignedProfile s (y*w)
    ‖hurwitzWeightedOrbitChord T x h a b g-((6/π^2:ℝ):ℂ)*(∫w in a..b,g w)‖≤
      C*(3+log (2*T*K^2))/T:=by
  obtain ⟨Z,z0,V⟩:=hurwitz_signed_profile_derivative (σ:=3/4) (by norm_num) (by norm_num)
  refine ⟨3*Z,by positivity,?_⟩
  intro K k1
  let a':=1/K*(1/K)
  let P:=Z*a'^(-(3/4):ℝ)
  let M:=K*P
  have kp:=zero_lt_one.trans_le k1
  have ap:0<a':=by dsimp only [a'];positivity
  have p0:0≤P:=mul_nonneg z0 (rpow_nonneg ap.le _)
  have m0:0≤M:=mul_nonneg kp.le p0
  have pm:P≤M:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right k1 p0
  have ki:1/K≤1:=(div_le_one kp).mpr k1
  have a1:a'≤1:=(mul_le_mul ki ki (by positivity) zero_le_one).trans_eq (one_mul _)
  have pow:a'^(-(3/4):ℝ)≤K^2:=by
    apply (rpow_le_rpow_of_exponent_ge ap a1 (show (-1:ℝ)≤-(3/4) by norm_num)).trans
    rw [Real.rpow_neg_one];dsimp only [a'];field_simp;norm_num
  have mp:M≤Z*K^3:=by
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pow z0) kp.le).trans_eq;ring
  have grow:K*(2*M+M*K)≤3*Z*K^5:=by
    have p2:=mul_le_mul_of_nonneg_right mp kp.le
    have p3:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right mp kp.le) kp.le
    have p4:=mul_nonneg (mul_nonneg z0 (pow_nonneg kp.le 4)) (sub_nonneg.mpr k1)
    nlinarith only [p2,p3,p4]
  refine ⟨K*(2*M+M*K),by positivity,grow,?_⟩
  intro T x y h a b big xl xh yl al ab bh hh s g
  have tp:0<T:=(by positivity : 0<2*K^2).trans_le big
  have xp:0<x:=(by positivity : 0<1/K).trans_le xl
  have yp:0<y:=(by positivity : 0<1/K).trans_le yl
  have test (w:ℝ) (hw:w∈Set.Icc a b) : DifferentiableAt ℝ g w ∧ ‖g w‖≤M ∧ ‖deriv g w‖≤M:=by
    have wl:=al.trans hw.1
    have wp:0<w:=(by positivity : 0<1/K).trans_le wl
    have q:=V s (mul_pos yp wp)
    have w0:a'≤y*w:=mul_le_mul yl wl (by positivity) yp.le
    have bound:Z*(y*w)^(-(3/4):ℝ)≤P:=mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos ap w0 (by norm_num)) z0
    have hd:HasDerivAt g (y • deriv (hurwitzNormalizedSignedProfile s) (y*w)) w:=by
      have yd:HasDerivAt (fun v:ℝ=>y*v) y w:=by simpa using! (hasDerivAt_id w).const_mul y
      exact q.1.hasDerivAt.scomp w yd
    refine ⟨hd.differentiableAt,(q.2.1.trans bound).trans pm,?_⟩
    rw [hd.deriv,norm_smul,Real.norm_eq_abs,abs_of_pos yp]
    have dy:=q.2.2.trans bound
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos yp wp)] at dy
    have kw:1≤K*w:=by simpa only [one_div,mul_inv_cancel₀ kp.ne'] using mul_le_mul_of_nonneg_left wl kp.le
    apply (show y*‖deriv (hurwitzNormalizedSignedProfile s) (y*w)‖≤K*((y*w)*‖deriv (hurwitzNormalizedSignedProfile s) (y*w)‖) by
      nlinarith only [mul_le_mul_of_nonneg_right kw (mul_nonneg yp.le (norm_nonneg (deriv (hurwitzNormalizedSignedProfile s) (y*w))))]).trans
    exact mul_le_mul_of_nonneg_left dy kp.le
  apply (hurwitz_weighted_orbit_chord k1 big xl xh al ab bh hh g test).trans
  have xs:1≤K*x:=by simpa only [one_div,mul_inv_cancel₀ kp.ne'] using mul_le_mul_of_nonneg_left xl kp.le
  have root:1≤2*T*K^2:=by
    have k2:1≤K^2:=one_le_pow₀ k1
    have t1:1≤T:=by linarith only [big,k2]
    linarith only [one_le_mul_of_one_le_of_one_le t1 k2]
  let e:=3+log (2*T*K^2)
  have ep:0≤e:=by dsimp only [e];linarith only [log_nonneg root]
  have c:2*M+M*(b-a)≤2*M+M*K:=by nlinarith only [mul_le_mul_of_nonneg_left bh m0,mul_nonneg m0 ((by positivity:0≤1/K).trans al)]
  rw [div_le_div_iff₀ (mul_pos tp xp) tp]
  change e*(2*M+M*(b-a))*T≤K*(2*M+M*K)*e*(T*x)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c ep) tp.le).trans
  nlinarith only [mul_le_mul_of_nonneg_right xs (mul_nonneg (mul_nonneg ep (show 0≤2*M+M*K by positivity)) tp.le)]

end YoungWu
end

-- HaarOrbitChart
section
open Matrix Real MeasureTheory Set Finset
open scoped Classical MatrixGroups
namespace YoungWu

noncomputable def hurwitzHaarRowChart (b c d:ℝ) (hd:d≠0):SL(2,ℝ):=
  ⟨!![(1+b*c)/d,b;c,d],by rw [Matrix.det_fin_two_of];field_simp;ring⟩

noncomputable def hurwitzOrbitRow (T n r:ℝ) (g:SL(2,ℝ)) : ℝ×ℝ :=
  (T*(n*g 0 1+r*g 1 1),(n*g 0 0+r*g 1 0)/T)

theorem hurwitz_orbit_row_coordinates {T d:ℝ} (tp:0<T) (dp:0<d) (b c n r:ℝ):
    let z:=hurwitzOrbitRow T n r (hurwitzHaarRowChart b c d dp.ne')
    z.1=T*(n*b+r*d) ∧ z.2=(n+c*z.1/T)/(T*d) ∧ T*d*z.2-c*z.1/T=n:=by
  change T*(n*b+r*d)=_ ∧ (n*((1+b*c)/d)+r*c)/T=_ ∧ _=n
  refine ⟨rfl,?_,?_⟩
  · change _=(n+c*(T*(n*b+r*d))/T)/(T*d);field_simp;ring
  · change T*d*((n*((1+b*c)/d)+r*c)/T)-c*(T*(n*b+r*d))/T=n;field_simp;ring

theorem hurwitz_haar_orbit_row_integral {T d n:ℝ} (tp:0<T) (dp:0<d) (np:0<n)
    (c r:ℝ) (F:ℝ→ℝ→ℂ):
    (∫b:ℝ,let z:=hurwitzOrbitRow T n r (hurwitzHaarRowChart b c d dp.ne')
          F z.1 z.2)=
      (T*n)⁻¹ • (∫v:ℝ,F v ((n+c*v/T)/(T*d))):=by
  let f:=fun v:ℝ=>F v ((n+c*v/T)/(T*d))
  let g:=fun v:ℝ=>f (v+T*r*d)
  calc
    _=∫b:ℝ,g ((T*n)*b):=by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun b=>by
        dsimp only [g,f];obtain ⟨z,q,_⟩:=hurwitz_orbit_row_coordinates tp dp b c n r
        rw [q,z];rw [show T*(n*b+r*d)=T*n*b+T*r*d by ring]
    _=|(T*n)⁻¹| • (∫v:ℝ,g v):=Measure.integral_comp_mul_left g (T*n)
    _=_:=by rw [abs_of_pos (inv_pos.mpr (mul_pos tp np)),show (∫v:ℝ,g v)=∫v:ℝ,f v from integral_add_right_eq_self f (T*r*d)]

theorem hurwitz_haar_orbit_row_totient {T d:ℝ} (tp:0<T) (dp:0<d) {n:ℕ} (np:0<n) (c:ℝ) (F:ℝ→ℝ→ℂ):
    (6/π^2/d:ℝ) • (∑r∈(range n).filter (fun r:ℕ=>IsCoprime (r:ℤ) (n:ℤ)),
      ∫b:ℝ,let z:=hurwitzOrbitRow T n r (hurwitzHaarRowChart b c d dp.ne')
           F z.1 z.2)=
    ((6/π^2)*((n.totient:ℝ)/n)/(T*d):ℝ) • (∫v:ℝ,F v (((n:ℝ)+c*v/T)/(T*d))):=by
  have p:0<(n:ℝ):=Nat.cast_pos.mpr np
  simp_rw [hurwitz_haar_orbit_row_integral tp dp p]
  rw [sum_const,hurwitz_primitive_orbit_card,←Nat.cast_smul_eq_nsmul ℝ,smul_smul,smul_smul]
  congr 1;field_simp

end YoungWu
end

-- PrimitiveOrbitEquiv
section
open Matrix
open scoped Classical MatrixGroups
namespace YoungWu

abbrev HurwitzOrbitResidues (n:ℕ):= {r:ℕ // r<n ∧ n.Coprime r}
abbrev HurwitzOrbitColumns (n:ℕ):= {z:(ℤ×ℤ)×(ℤ×ℤ) //
  IsCoprime z.1.1 z.1.2 ∧ IsCoprime z.2.1 z.2.2 ∧ z.1.1*z.2.2-z.1.2*z.2.1=(n:ℤ)}

private theorem detrow (g:SL(2,ℤ)):g 0 0*g 1 1-g 0 1*g 1 0=1:=by
  simpa only [Matrix.det_fin_two] using g.2

private theorem prim_end {n r:ℤ} (h:IsCoprime r n) (g:SL(2,ℤ)):
    IsCoprime (r*g 1 1+n*g 0 1) (r*g 1 0+n*g 0 0):=by
  obtain ⟨u,v,bz⟩:=h
  refine ⟨u*g 0 0-v*g 1 0,v*g 1 1-u*g 0 1,?_⟩
  linear_combination (u*r+v*n)*detrow g+bz

def hurwitzOrbitRepresentative {n:ℕ} (a:HurwitzOrbitResidues n × SL(2,ℤ)) : HurwitzOrbitColumns n:=by
  let r:ℤ:=a.1.val;let g:=a.2
  have cop:IsCoprime r (n:ℤ):=by simpa only [r,Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast] using a.1.property.2.symm
  refine ⟨((g 1 1,g 1 0),(r*g 1 1+(n:ℤ)*g 0 1,r*g 1 0+(n:ℤ)*g 0 0)),
    (Matrix.SpecialLinearGroup.isCoprime_row g 1).symm,prim_end cop g,?_⟩
  dsimp;linear_combination (n:ℤ)*detrow g

private theorem witness {n:ℕ} (a:HurwitzOrbitResidues n×SL(2,ℤ)) :
    let z:=(hurwitzOrbitRepresentative a).val
    let g:=a.2
    0≤(a.1.val:ℤ) ∧ (a.1.val:ℤ)<n ∧ IsCoprime (a.1.val:ℤ) (n:ℤ) ∧
    HurwitzPrimitiveOrbitCoordinates n a.1.val z.1 z.2 (g 0 1,g 0 0):=by
  intro z g
  refine ⟨by positivity,by exact_mod_cast a.1.property.1,?_,?_,rfl,rfl⟩
  · simpa only [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast] using a.1.property.2.symm
  · change g 1 1*g 0 0-g 1 0*g 0 1=1;linear_combination detrow g

private theorem bij {n:ℕ} (np:0<n):Function.Bijective (@hurwitzOrbitRepresentative n):=by
  have pos:0<(n:ℤ):=by exact_mod_cast np
  constructor
  · intro a b eq
    let z:=(hurwitzOrbitRepresentative a).val
    have norm:=hurwitz_primitive_orbit_normal pos (hurwitzOrbitRepresentative a).property.1
      (hurwitzOrbitRepresentative a).property.2.1 (hurwitzOrbitRepresentative a).property.2.2
    have wb:=witness b
    dsimp only at wb
    rw [←eq] at wb
    have uq:=norm.unique (y₁:=((a.1.val:ℤ),(a.2 0 1,a.2 0 0))) (y₂:=((b.1.val:ℤ),(b.2 0 1,b.2 0 0))) (witness a) wb
    have lab:(a.1.val:ℤ)=(b.1.val:ℤ):=congrArg Prod.fst uq
    have row:(a.2 0 1,a.2 0 0)=(b.2 0 1,b.2 0 0):=congrArg Prod.snd uq
    have col:(a.2 1 1,a.2 1 0)=(b.2 1 1,b.2 1 0):=congrArg (fun q:HurwitzOrbitColumns n=>q.val.1) eq
    apply Prod.ext (Subtype.ext (by exact_mod_cast lab))
    apply Subtype.ext;apply Matrix.ext;intro i j
    fin_cases i <;> fin_cases j
    · exact congrArg Prod.snd row
    · exact congrArg Prod.fst row
    · exact congrArg Prod.snd col
    · exact congrArg Prod.fst col
  · intro z
    obtain ⟨⟨r,e⟩,⟨r0,rn,rc,P⟩,_⟩:=hurwitz_primitive_orbit_normal pos z.property.1 z.property.2.1 z.property.2.2
    change 0≤r at r0;change r<n at rn
    change IsCoprime r (n:ℤ) at rc
    change HurwitzPrimitiveOrbitCoordinates n r z.val.1 z.val.2 e at P
    have ri:(r.toNat:ℤ)=r:=Int.toNat_of_nonneg r0
    have cop:n.Coprime r.toNat:=by
      have c:IsCoprime (r.toNat:ℤ) (n:ℤ):=ri.symm ▸ rc
      simpa only [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast] using c.symm
    let R:HurwitzOrbitResidues n:=⟨r.toNat,by exact_mod_cast (ri.trans_lt rn),cop⟩
    let g:SL(2,ℤ):=⟨!![e.2,e.1;z.val.1.2,z.val.1.1],by rw [Matrix.det_fin_two_of];linear_combination P.1⟩
    refine ⟨(R,g),Subtype.ext (Prod.ext rfl ?_)⟩
    apply Prod.ext
    · change (r.toNat:ℤ)*z.val.1.1+(n:ℤ)*e.1=z.val.2.1;rw [ri];exact P.2.1.symm
    · change (r.toNat:ℤ)*z.val.1.2+(n:ℤ)*e.2=z.val.2.2;rw [ri];exact P.2.2.symm

noncomputable def hurwitzPrimitiveOrbitEquiv {n:ℕ} (np:0<n):
    HurwitzOrbitResidues n × SL(2,ℤ) ≃ HurwitzOrbitColumns n:=
  Equiv.ofBijective hurwitzOrbitRepresentative (bij np)

end YoungWu
end

-- PrimitiveHaarUnfold
section
open Matrix MeasureTheory Set
open scoped Classical MatrixGroups ENNReal
namespace YoungWu

abbrev hurwitzIntegralModularEmbedding : SL(2,ℤ) →* SL(2,ℝ):=Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)

namespace HurwitzOrbit
scoped instance modularMeasurableSpace : MeasurableSpace (SL(2,ℝ)):=
  inferInstanceAs (MeasurableSpace {A:Matrix (Fin 2) (Fin 2) ℝ // A.det=1})

scoped instance modularMulMeasurable : MeasurableMul₂ (SL(2,ℝ)):=by
  constructor
  apply Measurable.subtype_mk
  apply measurable_pi_iff.mpr;intro i
  apply measurable_pi_iff.mpr;intro j
  change Measurable (fun z:SL(2,ℝ)×SL(2,ℝ)=> (z.1.1*z.2.1) i j)
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  have ev (i j:Fin 2):Measurable (fun g:SL(2,ℝ)=>g.1 i j):= (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (show Measurable (fun g:SL(2,ℝ)=>g.1) from measurable_subtype_coe))
  exact (((ev i 0).comp measurable_fst).mul ((ev 0 j).comp measurable_snd)).add
    (((ev i 1).comp measurable_fst).mul ((ev 1 j).comp measurable_snd))

scoped instance modularAction : MulAction (SL(2,ℤ)) (SL(2,ℝ)):=
  MulAction.compHom (SL(2,ℝ)) hurwitzIntegralModularEmbedding
end HurwitzOrbit
open scoped HurwitzOrbit

local instance modularCountable : Countable (SL(2,ℤ)):=by
  let F:=fun g:SL(2,ℤ)=>(g 0 0,g 0 1,g 1 0,g 1 1)
  apply (show Function.Injective F from ?_).countable
  intro a b q
  change (a 0 0,a 0 1,a 1 0,a 1 1)=(b 0 0,b 0 1,b 1 0,b 1 1) at q
  simp only [Prod.ext_iff] at q
  obtain ⟨c,d,e,h⟩:=q
  apply Subtype.ext;apply Matrix.ext;intro i j
  fin_cases i <;> fin_cases j
  exact c
  exact d
  exact e
  exact h

local instance measurableModular :
    MeasurableConstSMul (SL(2,ℤ)) (SL(2,ℝ)):=⟨fun γ=>measurable_id.const_mul (hurwitzIntegralModularEmbedding γ)⟩

local instance invariantModular
    (μ:Measure (SL(2,ℝ))) [μ.IsMulLeftInvariant]:SMulInvariantMeasure (SL(2,ℤ)) (SL(2,ℝ)) μ:=
  ⟨fun γ _ hs=>(measurePreserving_mul_left μ (hurwitzIntegralModularEmbedding γ)).measure_preimage hs.nullMeasurableSet⟩

noncomputable def hurwitzModularRow (g:SL(2,ℝ)) (v:ℤ×ℤ):ℝ×ℝ:=
  ((v.1:ℝ)*g 1 1+(v.2:ℝ)*g 0 1,(v.1:ℝ)*g 1 0+(v.2:ℝ)*g 0 0)

private theorem row_basis (γ:SL(2,ℤ)) (g:SL(2,ℝ)) (u v:ℤ):
    hurwitzModularRow g (u*γ 1 1+v*γ 0 1,u*γ 1 0+v*γ 0 0)=
      hurwitzModularRow (γ • g) (u,v):=by
  change _=hurwitzModularRow (hurwitzIntegralModularEmbedding γ*g) (u,v)
  unfold hurwitzModularRow
  change _=(_*((hurwitzIntegralModularEmbedding γ).1*g.1) 1 1+_*((hurwitzIntegralModularEmbedding γ).1*g.1) 0 1,
    _*((hurwitzIntegralModularEmbedding γ).1*g.1) 1 0+_*((hurwitzIntegralModularEmbedding γ).1*g.1) 0 0)
  have val (i j:Fin 2):(hurwitzIntegralModularEmbedding γ).1 i j=(γ.1 i j:ℝ):=rfl
  ext <;> simp only [Matrix.mul_apply,Fin.sum_univ_two,Int.cast_add,Int.cast_mul,val] <;> ring

private theorem orbit_test {β:Type*} {n:ℕ} (F:(ℝ×ℝ)→(ℝ×ℝ)→β) (r:HurwitzOrbitResidues n) (γ:SL(2,ℤ)) (g:SL(2,ℝ)):
    let z:=(hurwitzOrbitRepresentative (r,γ)).val
    F (hurwitzModularRow g z.1) (hurwitzModularRow g z.2)=
      F (hurwitzModularRow (γ • g) (1,0)) (hurwitzModularRow (γ • g) (r.val,n)):=by
  dsimp only
  rw [←row_basis γ g 1 0,←row_basis γ g (r.val:ℤ) n]
  simp only [one_mul,zero_mul,add_zero];rfl

theorem hurwitz_primitive_orbits_unfold
    (μ:Measure (SL(2,ℝ))) [μ.IsMulLeftInvariant] {D:Set (SL(2,ℝ))} (fd:IsFundamentalDomain (SL(2,ℤ)) D μ)
    {n:ℕ} (np:0<n) (F:(ℝ×ℝ)→(ℝ×ℝ)→ℝ≥0∞)
    (me:∀z:HurwitzOrbitColumns n,Measurable (fun g:SL(2,ℝ)=>F (hurwitzModularRow g z.val.1) (hurwitzModularRow g z.val.2))):
    (∫⁻g in D,∑'z:HurwitzOrbitColumns n,F (hurwitzModularRow g z.val.1) (hurwitzModularRow g z.val.2) ∂μ)=
      ∑'r:HurwitzOrbitResidues n,∫⁻g,F (hurwitzModularRow g (1,0)) (hurwitzModularRow g (r.val,n)) ∂μ:=by
  let f (z:HurwitzOrbitColumns n) (g:SL(2,ℝ)):=F (hurwitzModularRow g z.val.1) (hurwitzModularRow g z.val.2)
  let Φ (r:HurwitzOrbitResidues n) (g:SL(2,ℝ)):=F (hurwitzModularRow g (1,0)) (hurwitzModularRow g (r.val,n))
  change (∫⁻g in D,∑'z,f z g ∂μ)=∑'r,∫⁻g,Φ r g ∂μ
  rw [lintegral_tsum (fun z=>(me z).aemeasurable),←(hurwitzPrimitiveOrbitEquiv np).tsum_eq (fun z=>∫⁻g in D,f z g ∂μ)]
  change (∑'q:HurwitzOrbitResidues n×SL(2,ℤ),∫⁻g in D,f (hurwitzOrbitRepresentative (q.1,q.2)) g ∂μ)=_
  rw [tsum_prod (f:=fun r γ=>∫⁻g in D,f (hurwitzOrbitRepresentative (r,γ)) g ∂μ)]
  apply tsum_congr;intro r
  rw [fd.lintegral_eq_tsum'' (Φ r)]
  apply tsum_congr;intro γ
  apply lintegral_congr;intro g
  exact orbit_test F r γ g

theorem hurwitz_primitive_orbits_unfold_complex (μ:Measure (SL(2,ℝ))) [μ.IsMulLeftInvariant]
    {D:Set (SL(2,ℝ))} (fd:IsFundamentalDomain (SL(2,ℤ)) D μ)
    {n:ℕ} (np:0<n) (F:(ℝ×ℝ)→(ℝ×ℝ)→ℂ)
    (me:∀z:HurwitzOrbitColumns n,Measurable (fun g:SL(2,ℝ)=>F (hurwitzModularRow g z.val.1) (hurwitzModularRow g z.val.2)))
    (hi:∀r:HurwitzOrbitResidues n,Integrable (fun g:SL(2,ℝ)=>F (hurwitzModularRow g (1,0)) (hurwitzModularRow g (r.val,n))) μ):
    (∫g in D,∑'z:HurwitzOrbitColumns n,F (hurwitzModularRow g z.val.1) (hurwitzModularRow g z.val.2) ∂μ)=
      ∑'r:HurwitzOrbitResidues n,∫g,F (hurwitzModularRow g (1,0)) (hurwitzModularRow g (r.val,n)) ∂μ:=by
  let f (z:HurwitzOrbitColumns n) (g:SL(2,ℝ)):=F (hurwitzModularRow g z.val.1) (hurwitzModularRow g z.val.2)
  let Φ (r:HurwitzOrbitResidues n) (g:SL(2,ℝ)):=F (hurwitzModularRow g (1,0)) (hurwitzModularRow g (r.val,n))
  let ν:=μ.restrict D
  let B (z:HurwitzOrbitColumns n):=∫⁻g,‖f z g‖ₑ ∂ν
  have small:(∑'z,B z)≠⊤:=by
    have H:=hurwitz_primitive_orbits_unfold μ fd np (fun a b=>‖F a b‖ₑ) (fun z=>(me z).eNorm)
    change (∫⁻g,∑'z,‖f z g‖ₑ ∂ν)=∑'r,∫⁻g,‖Φ r g‖ₑ ∂μ at H
    rw [lintegral_tsum (fun z=>(me z).eNorm.aemeasurable)] at H
    change (∑'z,B z)=_ at H
    rw [H]
    let _ : Finite (HurwitzOrbitResidues n):=Finite.of_injective (fun r:HurwitzOrbitResidues n=>(⟨r.val,r.property.1⟩:Fin n)) (fun a b h=>Subtype.ext (congrArg Fin.val h))
    let _:=Fintype.ofFinite (HurwitzOrbitResidues n)
    rw [tsum_fintype];exact ENNReal.sum_ne_top.mpr (fun r _=>(hi r).2.ne)
  have M:=ENNReal.summable_toReal small
  have abs:Summable (fun z:HurwitzOrbitColumns n=>∫g,f z g ∂ν):=by
    apply M.of_norm_bounded
    intro z
    simpa only [B,ofReal_norm] using norm_integral_le_lintegral_norm (μ:=ν) (f z)
  let E:=hurwitzPrimitiveOrbitEquiv np
  have pair:Summable (fun w:HurwitzOrbitResidues n×SL(2,ℤ)=>∫g,f (E w) g ∂ν):=E.summable_iff.mpr abs
  change (∫g,∑'z,f z g ∂ν)=∑'r,∫g,Φ r g ∂μ
  rw [integral_tsum (fun z=>(me z).aestronglyMeasurable) small,←E.tsum_eq (fun z=>∫g,f z g ∂ν),pair.tsum_prod]
  apply tsum_congr;intro r
  rw [fd.integral_eq_tsum'' (Φ r) (hi r)]
  apply tsum_congr;intro γ
  apply integral_congr_ae;exact Filter.Eventually.of_forall (orbit_test F r γ)

end YoungWu
end

-- HaarCompleteChart
section
open Matrix Real MeasureTheory Set Finset
open scoped Classical MatrixGroups
namespace YoungWu

private theorem full {u v j c a b:ℝ} {N:ℕ} (jp:0<j) (ha:u=j*a+c) (hb:v=j*b+c)
    (u1:1≤u) (uv:u≤v) (vn:v≤N) (f:ℝ→ℂ):
    (∑n∈Finset.Icc 1 N,(if ((n:ℝ)-c)/j∈Set.Ioc a b then f (((n:ℝ)-c)/j) else 0)*((n.totient:ℂ)/n))=
    ∑n∈Finset.Ioc ⌊u⌋₊ ⌊v⌋₊,f (((n:ℝ)-c)/j)*((n.totient:ℂ)/n):=by
  let S:=Finset.Ioc ⌊u⌋₊ ⌊v⌋₊
  have mem (n:ℕ):n∈S ↔ ((n:ℝ)-c)/j∈Set.Ioc a b:=by
    dsimp only [S];rw [Finset.mem_Ioc,Set.mem_Ioc,Nat.floor_lt (zero_le_one.trans u1),Nat.le_floor_iff (zero_le_one.trans (u1.trans uv)),lt_div_iff₀ jp,div_le_iff₀ jp]
    rw [ha,hb];constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith only [h,g,mul_comm j a,mul_comm j b]
  have sub:S⊆Finset.Icc 1 N:=by
    intro n h;obtain ⟨l,r⟩:=Finset.mem_Ioc.mp h
    exact Finset.mem_Icc.mpr ⟨by omega,r.trans (Nat.floor_le_of_le vn)⟩
  let H:=fun n:ℕ=>(if ((n:ℝ)-c)/j∈Set.Ioc a b then f (((n:ℝ)-c)/j) else 0)*((n.totient:ℂ)/n)
  change (∑n∈Finset.Icc 1 N,H n)=_
  rw [←sum_subset sub (f:=H) (fun n _ hh=>by simp only [H,ite_eq_right (fun x=>hh ((mem n).mpr x)),zero_mul])]
  exact sum_congr rfl (fun n hn=>by simp only [H,ite_eq_left ((mem n).mp hn)])

theorem hurwitz_haar_all_rows {T d c a b:ℝ} (tp:0<T) (dp:0<d) {N:ℕ}
    (S:Set ℝ) (sm:MeasurableSet S) (F:ℝ→ℝ→ℂ)
    (bounds:∀v∈S,1≤T*d*a-c*v/T ∧ T*d*a-c*v/T≤T*d*b-c*v/T ∧ T*d*b-c*v/T≤N)
    (int:∀n∈Finset.Icc 1 N,IntegrableOn (fun v:ℝ=>
      let w:=((n:ℝ)+c*v/T)/(T*d)
      if w∈Set.Ioc a b then F v w else 0) S):
    let test (v w:ℝ):=S.indicator (fun z=>if w∈Set.Ioc a b then F z w else 0) v
    (∑n∈Finset.Icc 1 N,(6/π^2/d:ℝ) • (∑r∈(range n).filter (fun r:ℕ=>IsCoprime (r:ℤ) (n:ℤ)),
      ∫z:ℝ,let q:=hurwitzOrbitRow T n r (hurwitzHaarRowChart z c d dp.ne')
           test q.1 q.2))=
      ((6/π^2:ℝ):ℂ)*(∫v in S,hurwitzWeightedOrbitChord T d (-(c*v/T)) a b (F v)):=by
  intro test
  let η:ℂ:=((6/π^2:ℝ):ℂ)
  let K (n:ℕ):ℂ:=η*((n.totient:ℂ)/n)/((T*d:ℝ):ℂ)
  let G (n:ℕ) (v:ℝ):=let w:=((n:ℝ)+c*v/T)/(T*d)
                       if w∈Set.Ioc a b then F v w else 0
  have line (n:ℕ) (hn:n∈Finset.Icc 1 N) :
      (6/π^2/d:ℝ) • (∑r∈(range n).filter (fun r:ℕ=>IsCoprime (r:ℤ) (n:ℤ)),
      ∫z:ℝ,let q:=hurwitzOrbitRow T n r (hurwitzHaarRowChart z c d dp.ne');test q.1 q.2)=
      ∫v in S,K n*G n v:=by
    rw [hurwitz_haar_orbit_row_totient tp dp (show 0<n from (Finset.mem_Icc.mp hn).1) c test,MeasureTheory.integral_const_mul,Complex.real_smul]
    have w:(fun v:ℝ=>test v (((n:ℝ)+c*v/T)/(T*d)))=S.indicator (G n):=by
      funext v;by_cases hv:v∈S <;> simp [test,G,hv]
    rw [w,integral_indicator sm];dsimp only [K,η];push_cast;rfl
  rw [sum_congr rfl line,←integral_finsetSum _ (fun n hn=>(int n hn).const_mul (K n)),← MeasureTheory.integral_const_mul]
  apply setIntegral_congr_fun sm;intro v hv
  have ineq:=bounds v hv
  have H:=full (j:=T*d) (c:=-(c*v/T)) (a:=a) (b:=b) (mul_pos tp dp)
    (show T*d*a-c*v/T=T*d*a+ -(c*v/T) by ring) (show T*d*b-c*v/T=T*d*b+ -(c*v/T) by ring) ineq.1 ineq.2.1 ineq.2.2 (F v)
  simp only [sub_neg_eq_add] at H
  change (∑n∈Finset.Icc 1 N,K n*G n v)=η*hurwitzWeightedOrbitChord T d (-(c*v/T)) a b (F v)
  unfold hurwitzWeightedOrbitChord
  simp only [sub_neg_eq_add,←sub_eq_add_neg]
  rw [←H]
  rw [←mul_div_assoc,mul_sum,Finset.sum_div]
  apply sum_congr rfl;intro n _
  dsimp only [K,G];ring

end YoungWu
end

-- OppositeHaarBox
section
open Matrix Real Set Finset MeasureTheory
open scoped Classical MatrixGroups
namespace YoungWu


noncomputable def hurwitzHaarRadialOrbitSum (N:ℕ) (T c d a b:ℝ) (dp:0<d) (S:Set ℝ) (s:Bool):ℂ:=
  let test (v w:ℝ):=S.indicator (fun z=>if w∈Set.Ioc a b then hurwitzNormalizedSignedProfile s (z*w) else 0) v
  ∑n∈Finset.Icc 1 N,(6/π^2/d:ℝ) • (∑r∈(range n).filter (fun r:ℕ=>IsCoprime (r:ℤ) (n:ℤ)),
      ∫z:ℝ,let q:=hurwitzOrbitRow T n r (hurwitzHaarRowChart z c d dp.ne')
           test q.1 q.2)

theorem hurwitz_opposite_haar_radial_box_uniform :
    ∃D:ℝ,0≤D ∧ ∀K:ℝ,1≤K →
    ∃C:ℝ,0≤C ∧ C≤D*K^5 ∧ ∀ {T c d a b:ℝ} (dp:0<d),2*K^2≤T → 1/K≤d → d≤K → |c|≤K →
    1/K≤a → a≤b → b≤K → ∀(S:Set ℝ),MeasurableSet S → S⊆Set.Icc (1/K) K → ∀ s:Bool,
    ‖hurwitzHaarRadialOrbitSum ⌈2*T*K^2⌉₊ T c d a b dp S s-
      (((6/π^2:ℝ):ℂ)^2)*(∫v in S,∫w in a..b,hurwitzNormalizedSignedProfile s (v*w))‖≤
      (6/π^2)*(C*(3+log (2*T*K^2))/T)*volume.real S:=by
  obtain ⟨D,d0,all⟩:=hurwitz_physical_radial_orbit_chord_uniform
  refine ⟨D,d0,?_⟩
  intro K k1
  obtain ⟨C,c0,cost,H⟩:=all K k1
  refine ⟨C,c0,cost,?_⟩
  intro T c d a b dp big dx dK hc al ab bh S sm sub s
  let N:=⌈2*T*K^2⌉₊
  let E:=hurwitzNormalizedSignedProfile s
  let η:ℂ:=((6/π^2:ℝ):ℂ)
  let F (v w:ℝ):=E (v*w)
  let G (n:ℕ) (v:ℝ):=let w:=((n:ℝ)+c*v/T)/(T*d)
                       if w∈Set.Ioc a b then F v w else 0
  let W (v:ℝ):=hurwitzWeightedOrbitChord T d (-(c*v/T)) a b (F v)
  let B (v:ℝ):=∫w in a..b,F v w
  have kp:=zero_lt_one.trans_le k1
  have tp:0<T:=(by positivity:0<2*K^2).trans_le big
  have pp:0<1/K:=by positivity
  have size:volume S<⊤:=(measure_mono sub).trans_lt measure_Icc_lt_top
  have shear {v:ℝ} (hv:v∈S):|-(c*v/T)|≤K^2/T:=by
    rw [abs_neg,abs_div,abs_mul,abs_of_pos tp,abs_of_pos (pp.trans_le (sub hv).1)]
    exact div_le_div_of_nonneg_right ((mul_le_mul hc (sub hv).2 (pp.trans_le (sub hv).1).le kp.le).trans_eq (sq K).symm) tp.le
  have range_bound (v:ℝ) (hv:v∈S) :
      1≤T*d*a-c*v/T ∧ T*d*a-c*v/T≤T*d*b-c*v/T ∧ T*d*b-c*v/T≤(N:ℝ):=by
    have q:=hurwitz_primitive_orbit_chord_box k1 big dx dK al ab bh (shear hv)
    simp only [←sub_eq_add_neg] at q
    exact ⟨q.1,sub_le_sub_right (mul_le_mul_of_nonneg_left ab (mul_pos tp dp).le) _,q.2.1.trans (Nat.le_ceil _)⟩
  obtain ⟨Z,z0,V⟩:=hurwitz_signed_profile_lipschitz (mul_pos pp pp)
  have bound {v w:ℝ} (hv:v∈S) (hw:w∈Set.Icc a b):‖F v w‖≤Z:=(V s).1 _ (mul_le_mul (sub hv).1 (al.trans hw.1) pp.le (pp.trans_le (sub hv).1).le)
  have int (n:ℕ):IntegrableOn (G n) S:=by
    let u:=fun v:ℝ=>((n:ℝ)+c*v/T)/(T*d)
    have um:Measurable u:=by dsimp only [u];fun_prop
    have em:Measurable E:=hurwitz_signed_profile_measurable s
    have im:Measurable (G n):=by
      change Measurable (fun v:ℝ=>if u v∈Set.Ioc a b then E (v*u v) else 0)
      exact Measurable.ite (measurableSet_Ioc.preimage um) (em.comp (measurable_id.mul um)) measurable_const
    apply (integrableOn_const (C:=Z) size.ne).mono' im.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) sm] with v hv
    dsimp only [G];split
    next h=>exact bound hv ⟨h.1.le,h.2⟩
    next=>simpa only [norm_zero] using z0
  have row:=hurwitz_haar_all_rows tp dp S sm F range_bound (fun n _=>int n)
  change hurwitzHaarRadialOrbitSum N T c d a b dp S s=η*(∫v in S,W v) at row
  have wi:IntegrableOn W S:=by
    let J:=fun v:ℝ=>(∑n∈Finset.Icc 1 N,G n v*((n.totient:ℂ)/n))/((T*d:ℝ):ℂ)
    have ji:IntegrableOn J S:=(integrable_finsetSum _ (fun n _=>(int n).mul_const ((n.totient:ℂ)/n))).div_const _
    apply ji.congr_fun _ sm
    intro v hv;have h:=range_bound v hv
    have q:=full (j:=T*d) (c:=-(c*v/T)) (a:=a) (b:=b) (mul_pos tp dp) (by ring_nf) (by ring_nf) h.1 h.2.1 h.2.2 (F v)
    dsimp only [J,W,hurwitzWeightedOrbitChord,G];simp only [sub_neg_eq_add,←sub_eq_add_neg] at q ⊢;rw [q]
  have bi:IntegrableOn B S:=by
    have mm:Measurable (Function.uncurry F):=(hurwitz_signed_profile_measurable s).comp (measurable_fst.mul measurable_snd)
    have meas:Measurable B:=by
      simp only [B,intervalIntegral.integral_of_le ab]
      exact (mm.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Set.Ioc a b))).measurable
    apply (integrableOn_const (C:=Z*(b-a)) size.ne).mono' meas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) sm] with v hv
    change ‖∫w in a..b,F v w‖≤_
    rw [intervalIntegral.integral_of_le ab,←volume_real_Ioc_of_le ab]
    exact norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top (fun w hw=>bound hv ⟨hw.1.le,hw.2⟩)
  change ‖hurwitzHaarRadialOrbitSum N T c d a b dp S s-η^2*(∫v in S,B v)‖≤_
  rw [row,show η*(∫v in S,W v)-η^2*(∫v in S,B v)=∫v in S,η*(W v-η*B v) by
    rw [MeasureTheory.integral_const_mul,integral_sub wi (bi.const_mul η),MeasureTheory.integral_const_mul];ring]
  apply norm_setIntegral_le_of_norm_le_const size
  intro v hv;rw [norm_mul,show ‖η‖=(6/π^2:ℝ) by dsimp only [η];rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤6/π^2)]]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact H big dx dK (sub hv).1 al ab bh (shear hv) s

end YoungWu
end

-- PrimitiveHaarSupport
section
open Matrix Real MeasureTheory Set Finset
open scoped Classical MatrixGroups
namespace YoungWu

abbrev HurwitzAllPrimitiveColumns:={z:(ℤ×ℤ)×(ℤ×ℤ) // IsCoprime z.1.1 z.1.2 ∧ IsCoprime z.2.1 z.2.2}

def hurwitzOrbitSignedDet (z:HurwitzAllPrimitiveColumns):ℤ:=z.val.1.1*z.val.2.2-z.val.1.2*z.val.2.1

theorem hurwitz_modular_row_det (g:SL(2,ℝ)) (v w:ℤ×ℤ):
    let x:=hurwitzModularRow g v
    let y:=hurwitzModularRow g w
    x.1*y.2-x.2*y.1=((v.1*w.2-v.2*w.1:ℤ):ℝ):=by
  have det:g 0 0*g 1 1-g 0 1*g 1 0=1:=by simpa only [Matrix.det_fin_two] using g.2
  dsimp only [hurwitzModularRow];push_cast
  linear_combination ((v.1:ℝ)*w.2-v.2*w.1)*det

private def fiberEquiv {n:ℕ} (np:0<n):
    ((fun z:HurwitzAllPrimitiveColumns=>(hurwitzOrbitSignedDet z).toNat) ⁻¹' ({n}:Set ℕ)) ≃ HurwitzOrbitColumns n where
  toFun z:=⟨z.val.val,z.val.property.1,z.val.property.2,by
    have h:(hurwitzOrbitSignedDet z.val).toNat=n:=z.property
    change hurwitzOrbitSignedDet z.val=(n:ℤ);omega⟩
  invFun z:=⟨⟨z.val,z.property.1,z.property.2.1⟩,by
    change (z.val.1.1*z.val.2.2-z.val.1.2*z.val.2.1).toNat=n
    rw [z.property.2.2,Int.toNat_natCast]⟩
  left_inv _:=rfl
  right_inv _:=rfl

private theorem bounded_row (g:SL(2,ℝ)) {K:ℝ} (k0:0≤K) :
    ∃N:ℕ,∀v:ℤ×ℤ, |(hurwitzModularRow g v).1|≤K→|(hurwitzModularRow g v).2|≤K→
      v.1∈Set.Icc (-(N:ℤ)) N ∧ v.2∈Set.Icc (-(N:ℤ)) N:=by
  let S:=|g 0 0| + |g 0 1| + |g 1 0| + |g 1 1|
  obtain ⟨N,hN⟩:=exists_nat_ge (K*S)
  refine ⟨N,fun v h1 h2=>?_⟩
  let z:=hurwitzModularRow g v
  have det:g 0 0*g 1 1-g 0 1*g 1 0=1:=by simpa only [Matrix.det_fin_two] using g.2
  have e1:(v.1:ℝ)=g 0 0*z.1-g 0 1*z.2:=by dsimp only [z,hurwitzModularRow];linear_combination -(v.1:ℝ)*det
  have e2:(v.2:ℝ)=g 1 1*z.2-g 1 0*z.1:=by dsimp only [z,hurwitzModularRow];linear_combination -(v.2:ℝ)*det
  have bound {i:ℤ} {a b u w:ℝ} (eq:(i:ℝ)=a*u-b*w) (as:|a| + |b|≤S) (h:|u|≤K) (j:|w|≤K):i∈Set.Icc (-(N:ℤ)) N:=by
    have q:|(i:ℝ)|≤N:=by
      rw [eq]
      apply (abs_sub ..).trans
      rw [abs_mul,abs_mul]
      apply (add_le_add (mul_le_mul_of_nonneg_left h (abs_nonneg _)) (mul_le_mul_of_nonneg_left j (abs_nonneg _))).trans
      rw [←add_mul]
      exact (mul_le_mul_of_nonneg_right as k0).trans (by simpa only [mul_comm K S] using hN)
    exact_mod_cast abs_le.mp q
  exact ⟨bound e1 (by dsimp [S];linarith [abs_nonneg (g 1 0),abs_nonneg (g 1 1)]) h1 h2,
    bound e2 (by dsimp [S];linarith [abs_nonneg (g 0 0),abs_nonneg (g 0 1)]) h2 h1⟩

theorem hurwitz_primitive_rows_partition {T K:ℝ} (k1:1≤K) (big:2*K^2≤T) (g:SL(2,ℝ))
    (F:(ℝ×ℝ)→(ℝ×ℝ)→ℂ)
    (scope:∀x y,F x y≠0→1/K≤x.1 ∧ x.1≤K ∧ |x.2|≤K ∧ |T*y.1|≤K ∧ 1/K≤y.2/T ∧ y.2/T≤K):
    let f:=fun (z:(ℤ×ℤ)×(ℤ×ℤ))=>F (hurwitzModularRow g z.1) (hurwitzModularRow g z.2)
    (∑'z:HurwitzAllPrimitiveColumns,f z.val)=
      ∑n∈Finset.Icc 1 ⌈2*T*K^2⌉₊,∑'z:HurwitzOrbitColumns n,f z.val:=by
  intro f
  let δ:=fun z:HurwitzAllPrimitiveColumns=>(hurwitzOrbitSignedDet z).toNat
  have kp:=zero_lt_one.trans_le k1
  have k2:=one_le_pow₀ k1 (n:=2)
  have t1:1≤T:=by linarith only [big,k2]
  have tp:=zero_lt_one.trans_le t1
  have pp:0<1/K:=by positivity
  have data {z:HurwitzAllPrimitiveColumns} (h:f z.val≠0):δ z∈Finset.Icc 1 ⌈2*T*K^2⌉₊:=by
    let x:=hurwitzModularRow g z.val.1;let y:=hurwitzModularRow g z.val.2
    obtain ⟨xl,xu,xc,yc,yl,yu⟩:=scope x y h
    have sh:|-(x.2*(T*y.1)/T)|≤K^2/T:=by
      rw [abs_neg,abs_div,abs_mul,abs_of_pos tp];apply div_le_div_of_nonneg_right _ tp.le
      exact (mul_le_mul xc yc (abs_nonneg _) kp.le).trans_eq (sq K).symm
    have m:=hurwitz_primitive_orbit_chord_box k1 big xl xu yl (le_refl _) yu sh
    have E:T*x.1*(y.2/T)+ -(x.2*(T*y.1)/T)=(hurwitzOrbitSignedDet z:ℝ):=by
      rw [←show x.1*y.2-x.2*y.1=(hurwitzOrbitSignedDet z:ℝ) from hurwitz_modular_row_det g ..]
      field_simp;ring
    rw [E] at m
    have up:((hurwitzOrbitSignedDet z:ℤ):ℝ)≤(⌈2*T*K^2⌉₊:ℝ):=m.2.1.trans (Nat.le_ceil _)
    have down:(1:ℤ)≤hurwitzOrbitSignedDet z:=by exact_mod_cast m.1
    have hi:hurwitzOrbitSignedDet z≤(⌈2*T*K^2⌉₊:ℤ):=by exact_mod_cast up
    dsimp only [δ];apply Finset.mem_Icc.mpr;omega
  have kt:K≤K*T:=by simpa only [mul_one] using mul_le_mul_of_nonneg_left t1 kp.le
  obtain ⟨N,bd⟩:=bounded_row g (mul_nonneg kp.le tp.le)
  let A:=Set.Icc (-(N:ℤ)) N
  have fin:A.Finite:=Set.finite_Icc ..
  let S:Set HurwitzAllPrimitiveColumns:=Subtype.val ⁻¹' ((A×ˢA)×ˢ(A×ˢA))
  have fs:S.Finite:=((fin.prod fin).prod (fin.prod fin)).preimage Subtype.val_injective.injOn
  have ins {z:HurwitzAllPrimitiveColumns} (h:f z.val≠0):z∈S:=by
    let x:=hurwitzModularRow g z.val.1;let y:=hurwitzModularRow g z.val.2
    obtain ⟨xl,xu,xc,yc,yl,yu⟩:=scope x y h
    have xabs:|x.1|≤K:=by rwa [abs_of_pos (pp.trans_le xl)]
    have y1:|y.1|≤K:=by
      rw [abs_mul,abs_of_pos tp] at yc
      exact (le_mul_of_one_le_left (abs_nonneg _) t1).trans yc
    have y2:|y.2|≤K*T:=by
      have a:0≤y.2:=by simpa only [zero_mul] using (le_div_iff₀ tp).mp (pp.trans_le yl).le
      rwa [abs_of_nonneg a,←div_le_iff₀ tp]
    exact ⟨bd z.val.1 (xabs.trans kt) (xc.trans kt),bd z.val.2 (y1.trans kt) y2⟩
  have sum:Summable (fun z:HurwitzAllPrimitiveColumns=>f z.val):=
    summable_of_ne_finset_zero (s:=fs.toFinset) (fun z hz=>Classical.byContradiction (fun hh=>hz (fs.mem_toFinset.mpr (ins hh))))
  rw [←(sum.hasSum.tsum_fiberwise δ).tsum_eq,tsum_eq_sum (s:=Finset.Icc 1 ⌈2*T*K^2⌉₊) (fun n hn=>by
    have zero (z:δ ⁻¹' ({n}:Set ℕ)):f z.val.val=0:=by
      by_contra h;exact hn ((show δ z.val=n from z.property) ▸ data h)
    simp only [zero,tsum_zero])]
  apply sum_congr rfl;intro n hn
  exact (fiberEquiv (Finset.mem_Icc.mp hn).1).tsum_eq (fun z=>f z.val)

end YoungWu
end

-- HeckePrimitivePacking
section
open Real Matrix MeasureTheory Set Finset
open scoped MatrixGroups Classical
namespace YoungWu

def hurwitzRowWindow (g:SL(2,ℝ)) (A B:ℝ):Set (ℤ×ℤ):={v | IsCoprime v.1 v.2 ∧
  A≤(hurwitzModularRow g v).1 ∧ (hurwitzModularRow g v).1≤2*A ∧ |(hurwitzModularRow g v).2|≤B}

private noncomputable def slope (g:SL(2,ℝ)) (A:ℝ) (v:ℤ×ℤ):ℝ:=
  4*A^2*(hurwitzModularRow g v).2/(hurwitzModularRow g v).1

private theorem slope_abs {g:SL(2,ℝ)} {v:ℤ×ℤ} {A B:ℝ} (ap:0<A)
    (h:v∈hurwitzRowWindow g A B): |slope g A v|≤4*A*B:=by
  let x:=hurwitzModularRow g v
  have xp:0<x.1:=ap.trans_le h.2.1
  have b0:0≤B:=(abs_nonneg _).trans h.2.2.2
  change |4*A^2*x.2/x.1|≤_
  rw [abs_div,abs_mul,abs_of_nonneg (by positivity:0≤4*A^2),abs_of_pos xp]
  apply (div_le_iff₀ xp).mpr
  calc
    4*A^2*|x.2|≤4*A^2*B:=mul_le_mul_of_nonneg_left h.2.2.2 (by positivity)
    _=(4*A*B)*A:=by ring
    _≤(4*A*B)*x.1:=mul_le_mul_of_nonneg_left h.2.1 (by positivity)

private theorem slope_injective {g:SL(2,ℝ)} {A B:ℝ} (ap:0<A):
    Set.InjOn (fun v:ℤ×ℤ=>⌊slope g A v⌋) (hurwitzRowWindow g A B):=by
  intro v hv w hw eq
  let x:=hurwitzModularRow g v
  let y:=hurwitzModularRow g w
  have xp:0<x.1:=ap.trans_le hv.2.1
  have yp:0<y.1:=ap.trans_le hw.2.1
  have close:|slope g A w-slope g A v|<1:=by
    have xx:=Int.floor_le (slope g A v);have yy:=Int.floor_le (slope g A w)
    have dx:=Int.lt_floor_add_one (slope g A v);have dy:=Int.lt_floor_add_one (slope g A w)
    change ⌊slope g A v⌋=⌊slope g A w⌋ at eq;rw [eq] at xx dx
    apply abs_lt.mpr;constructor <;> linarith
  have area:x.1*y.1≤4*A^2:=by
    calc
      _≤(2*A)*(2*A):=mul_le_mul hv.2.2.1 hw.2.2.1 yp.le (by positivity)
      _= _:=by ring
  have cross:4*A^2*(x.1*y.2-x.2*y.1)=x.1*y.1*(slope g A w-slope g A v):=by
    change _=x.1*y.1*(4*A^2*y.2/y.1-4*A^2*x.2/x.1);field_simp
  have absx:=congrArg abs cross
  rw [abs_mul (4*A^2),abs_mul (x.1*y.1),abs_of_nonneg (by positivity:0≤4*A^2),abs_of_pos (mul_pos xp yp)] at absx
  have sm:|x.1*y.2-x.2*y.1|<1:=by
    apply (lt_of_mul_lt_mul_left (a:=4*A^2) _ (by positivity))
    rw [mul_one,absx];exact (mul_lt_of_lt_one_right (mul_pos xp yp) close).trans_le area
  rw [show x.1*y.2-x.2*y.1=((v.1*w.2-v.2*w.1:ℤ):ℝ) from hurwitz_modular_row_det g v w] at sm
  have iz:|v.1*w.2-v.2*w.1|<(1:ℤ):=by exact_mod_cast sm
  have det:v.1*w.2-v.2*w.1=0:=by have bounds:=abs_lt.mp iz;omega
  rcases hurwitz_primitive_orbit_collinear hv.1 hw.1 det with h|h
  · exact h.symm
  · have neg:(hurwitzModularRow g w).1= -(hurwitzModularRow g v).1:=by rw [h];dsimp [hurwitzModularRow];push_cast;ring
    change y.1= -x.1 at neg;linarith

theorem hurwitz_primitive_window_card (g:SL(2,ℝ)) {A B:ℝ} (ap:0<A)
    (S:Finset (ℤ×ℤ)) (hs:∀v∈S,v∈hurwitzRowWindow g A B):
    S.card≤2*⌈4*A*B⌉₊+1:=by
  let N:=⌈4*A*B⌉₊
  have sm:S.card≤(Finset.Icc (-(N:ℤ)) (N:ℤ)).card:=by
    apply Finset.card_le_card_of_injOn (fun v=>⌊slope g A v⌋)
    · intro v hv;apply Finset.mem_Icc.mpr
      have e:=abs_le.mp (slope_abs ap (hs v hv))
      have hN:4*A*B≤(N:ℝ):=Nat.le_ceil _
      constructor
      · apply Int.le_floor.mpr;push_cast;linarith only [e.1,hN]
      · apply Int.floor_le_floor at hN
        exact (Int.floor_le_floor e.2).trans (by simpa using hN)
    · exact (slope_injective ap).mono (fun v hv=>hs v hv)
  exact sm.trans_eq (by rw [Int.card_Icc];omega)

theorem hurwitz_primitive_window_finite (g:SL(2,ℝ)) {A B:ℝ} (ap:0<A):
    (hurwitzRowWindow g A B).Finite:=by
  by_contra h;have inf:Set.Infinite (hurwitzRowWindow g A B):=h
  obtain ⟨S,hS,count⟩:=inf.exists_subset_card_eq (2*⌈4*A*B⌉₊+2)
  have b:=hurwitz_primitive_window_card g ap S (fun _ hv=>hS hv)
  omega

end YoungWu
end

-- SinglePrimitiveSection
section
open Matrix Real Set
open scoped Classical MatrixGroups YoungWu.HurwitzOrbit
namespace YoungWu
open private raw_orbit from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part015OppositeHaarChord

abbrev HurwitzPrimitiveVector:={x:ℤ×ℤ // IsCoprime x.1 x.2}

noncomputable def hurwitzPrimitiveSiegel (f:(ℝ×ℝ)→ℂ) (g:SL(2,ℝ)):ℂ:=
  ∑'v:HurwitzPrimitiveVector,f (hurwitzModularRow g v.val)

private theorem basis_section {g:SL(2,ℝ)} (v:HurwitzPrimitiveVector) (hp:0<(hurwitzModularRow g v.val).1):
    ∃! y:ℤ×ℤ,v.val.1*y.2-v.val.2*y.1=1 ∧ (hurwitzModularRow g y).1∈Set.Ico 0 (hurwitzModularRow g v.val).1:=by
  let x:=v.val
  let B:=fun w:ℤ×ℤ=>(hurwitzModularRow g w).1
  change 0<B x at hp
  obtain ⟨u,t,bz⟩:=v.property
  let e:ℤ×ℤ:=(-t,u)
  have de:x.1*e.2-x.2*e.1=1:=by dsimp only [x,e];linear_combination bz
  let m:ℤ:=⌊B e/B x⌋
  let y:ℤ×ℤ:=(e.1-m*x.1,e.2-m*x.2)
  have dy:x.1*y.2-x.2*y.1=1:=by dsimp only [y];linear_combination de
  have byv:B y=B e-(m:ℝ)*B x:=by dsimp only [B,hurwitzModularRow,y];push_cast;ring
  have l:(m:ℝ)*B x≤B e:=(le_div_iff₀ hp).mp (Int.floor_le _)
  have r:B e<((m:ℝ)+1)*B x:=(div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
  have hy:B y∈Set.Ico 0 (B x):=⟨by linarith only [byv,l],by linarith only [byv,r]⟩
  refine ⟨y,⟨dy,hy⟩,?_⟩
  intro z hz
  let u:ℤ×ℤ:=(z.1-y.1,z.2-y.2)
  have du:x.1*u.2-x.2*u.1=0:=by dsimp only [u];linear_combination hz.1-dy
  obtain ⟨a,w,C⟩:=raw_orbit v.property du
  obtain ⟨_,c1,c2⟩:=C
  simp only [zero_mul,add_zero] at c1 c2
  have d:B z-B y=(a:ℝ)*B x:=by
    change (z.1:ℝ)*g 1 1+(z.2:ℝ)*g 0 1-((y.1:ℝ)*g 1 1+(y.2:ℝ)*g 0 1)=_
    have p:((z.1:ℝ)-y.1)=(a:ℝ)*x.1:=by exact_mod_cast c1
    have q:((z.2:ℝ)-y.2)=(a:ℝ)*x.2:=by exact_mod_cast c2
    dsimp only [B,hurwitzModularRow]
    linear_combination g 1 1*p+g 0 1*q
  have zz:B z∈Set.Ico 0 (B x):=hz.2
  have l:(-1:ℝ)<(a:ℝ):=by apply (mul_lt_mul_iff_left₀ hp).mp;rw [←d];linarith only [zz.1,hy.2]
  have r:(a:ℝ)<1:=by apply (mul_lt_mul_iff_left₀ hp).mp;rw [←d];linarith only [zz.2,hy.1]
  have al:(-1:ℤ)<a:=by exact_mod_cast l
  have ar:a<(1:ℤ):=by exact_mod_cast r
  have az:a=0:=by omega
  rw [az,zero_mul] at c1 c2
  exact Prod.ext (sub_eq_zero.mp c1) (sub_eq_zero.mp c2)

noncomputable def hurwitzSingleSectionTest (f:(ℝ×ℝ)→ℂ) (x y:ℝ×ℝ):ℂ:=
  if y.1∈Set.Ico 0 x.1 then f x else 0

theorem hurwitz_single_stabilizer_section (g:SL(2,ℝ)) (f:(ℝ×ℝ)→ℂ) (pos:∀x,f x≠0→0<x.1):
    (∑'z:HurwitzOrbitColumns 1,hurwitzSingleSectionTest f (hurwitzModularRow g z.val.1) (hurwitzModularRow g z.val.2))=
    ∑'v:HurwitzPrimitiveVector,f (hurwitzModularRow g v.val):=by
  let u:=fun v:HurwitzPrimitiveVector=>f (hurwitzModularRow g v.val)
  let V:=Function.support u
  have w (v:V):=basis_section v.val (pos _ v.property)
  let Z (v:V):HurwitzOrbitColumns 1:=
    let x:=v.val.val
    let y:=Classical.choose (w v)
    have d:x.1*y.2-x.2*y.1=1:=(Classical.choose_spec (w v)).1.1
    ⟨(x,y),v.val.property,⟨-x.2,x.1,by linear_combination d⟩,d⟩
  apply tsum_eq_tsum_of_ne_zero_bij Z
  · intro a b h
    exact Subtype.ext (Subtype.ext (congrArg (fun z:HurwitzOrbitColumns 1=>z.val.1) h))
  · intro z h
    have nz:hurwitzSingleSectionTest f (hurwitzModularRow g z.val.1) (hurwitzModularRow g z.val.2)≠0:=h
    have sy:(hurwitzModularRow g z.val.2).1∈Set.Ico 0 (hurwitzModularRow g z.val.1).1:=by
      by_contra n;exact nz (ite_eq_right n)
    rw [hurwitzSingleSectionTest,ite_eq_left sy] at nz
    let v:V:=⟨⟨z.val.1,z.property.1⟩,nz⟩
    refine ⟨v,Subtype.ext (Prod.ext rfl ?_)⟩
    exact ((Classical.choose_spec (w v)).2 z.val.2 ⟨z.property.2.2,sy⟩).symm
  · intro v
    exact ite_eq_left (Classical.choose_spec (w v)).1.2

end YoungWu
end

-- HeckeSiegelBound
section
open Real Matrix MeasureTheory Set Finset
open scoped Classical MatrixGroups YoungWu.HurwitzOrbit
namespace YoungWu

theorem hurwitz_primitive_siegel_measurable {f:(ℝ×ℝ)→ℂ} (mf:Measurable f):
    Measurable (hurwitzPrimitiveSiegel f):=by
  apply Measurable.tsum;intro v
  apply mf.comp
  have e (i j:Fin 2):Measurable (fun g:SL(2,ℝ)=>g i j):=(measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_subtype_coe)
  have row (j:Fin 2):Measurable (fun g:SL(2,ℝ)=>(v.val.1:ℝ)*g 1 j+(v.val.2:ℝ)*g 0 j):=
    ((e 1 j).const_mul (v.val.1:ℝ)).add ((e 0 j).const_mul (v.val.2:ℝ))
  exact (row 1).prodMk (row 0)

theorem hurwitz_primitive_siegel_norm {A B M:ℝ} (ap:0<A) (m0:0≤M)
    (f:(ℝ×ℝ)→ℂ) (bound:∀x,‖f x‖≤M)
    (scope:∀x,f x≠0→A≤x.1 ∧ x.1≤2*A ∧ |x.2|≤B) (g:SL(2,ℝ)):
    ‖hurwitzPrimitiveSiegel f g‖≤((2*⌈4*A*B⌉₊+1:ℕ):ℝ)*M:=by
  let W:Set HurwitzPrimitiveVector:=((↑):HurwitzPrimitiveVector→ℤ×ℤ) ⁻¹' hurwitzRowWindow g A B
  have fin:W.Finite:=(hurwitz_primitive_window_finite g ap).preimage Subtype.val_injective.injOn
  let S:=fin.toFinset
  have sub (v:HurwitzPrimitiveVector):v∈S ↔ v.val∈hurwitzRowWindow g A B:=fin.mem_toFinset
  have card:S.card≤2*⌈4*A*B⌉₊+1:=by
    have c:=hurwitz_primitive_window_card g ap (S.image Subtype.val) (fun v hv=>by
      obtain ⟨w,hw,rfl⟩:=mem_image.mp hv;exact (sub w).mp hw)
    simpa only [Finset.card_image_of_injective _ Subtype.val_injective] using c
  unfold hurwitzPrimitiveSiegel;rw [tsum_eq_sum (s:=S) (fun v hv=>by
    by_contra bad;exact hv ((sub v).mpr ⟨v.property,scope _ bad⟩))]
  refine (norm_sum_le ..).trans ?_
  calc
    _≤∑_∈S,M:=sum_le_sum (fun v _=>bound _)
    _=(S.card:ℝ)*M:=by simp
    _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast card) m0

end YoungWu
end

-- HeckeRealFrame
section
open Real Matrix MeasureTheory Set
open scoped MatrixGroups Classical
namespace YoungWu

open scoped HurwitzOrbit
scoped instance hurwitzSL2Borel : BorelSpace SL(2,ℝ):=inferInstanceAs (BorelSpace {m:Matrix (Fin 2) (Fin 2) ℝ // m.det=1})

abbrev HurwitzFramePoint:=(ℝ×ℝ)×ℝ

def hurwitzFrameRow (g:SL(2,ℝ)):ℝ×ℝ:=(g 1 0,g 1 1)
noncomputable def hurwitzFrameAbscissa (g:SL(2,ℝ)):ℝ:=
  (g 0 0*g 1 0+g 0 1*g 1 1)/((g 1 0)^2+(g 1 1)^2)
noncomputable def hurwitzFrameCoords (g:SL(2,ℝ)):HurwitzFramePoint:=(hurwitzFrameRow g,hurwitzFrameAbscissa g)

private theorem det_one (g:SL(2,ℝ)):g 0 0*g 1 1-g 0 1*g 1 0=1:=by
  simpa only [Matrix.det_fin_two] using g.property

theorem hurwitz_frame_row_nonzero (g:SL(2,ℝ)):hurwitzFrameRow g≠(0,0):=by
  intro h;have hc:=congrArg Prod.fst h;have hd:=congrArg Prod.snd h
  change g 1 0=0 at hc;change g 1 1=0 at hd
  have v:=det_one g;rw [hc,hd] at v;norm_num at v

private theorem radius_pos {c d:ℝ} (n:(c,d)≠(0,0)):0<c^2+d^2:=by
  have k:=not_and_or.mp (fun h: c=0 ∧ d=0 =>n (Prod.ext h.1 h.2))
  rcases k with k|k
  · nlinarith only [sq_pos_of_ne_zero k,sq_nonneg d]
  · nlinarith only [sq_pos_of_ne_zero k,sq_nonneg c]

noncomputable def hurwitzRealFrame (z:HurwitzFramePoint):SL(2,ℝ):=
  let c:=z.1.1;let d:=z.1.2;let x:=z.2
  if nz:(c,d)=(0,0) then 1 else
    ⟨!![d/(c^2+d^2)+x*c,-c/(c^2+d^2)+x*d;c,d],by
      rw [Matrix.det_fin_two];dsimp
      field_simp [(radius_pos nz).ne'];ring⟩

theorem hurwitz_frame_matrix {c d x:ℝ} (nz:(c,d)≠(0,0)):
    (hurwitzRealFrame ((c,d),x)).1=!![d/(c^2+d^2)+x*c,-c/(c^2+d^2)+x*d;c,d]:=by
  simp [hurwitzRealFrame,nz]

private theorem coords_identity (a b c d:ℝ) (det:a*d-b*c=1) (rr:c^2+d^2≠0):
    d/(c^2+d^2)+(a*c+b*d)/(c^2+d^2)*c=a ∧
      -c/(c^2+d^2)+(a*c+b*d)/(c^2+d^2)*d=b:=by
  constructor
  · field_simp [rr];nlinarith only [congrArg (·*d) det]
  · field_simp [rr];nlinarith only [congrArg (·*c) det]

theorem hurwitz_real_frame_coordinates (g:SL(2,ℝ)):hurwitzRealFrame (hurwitzFrameCoords g)=g:=by
  let c:=g 1 0;let d:=g 1 1
  have nz:(c,d)≠(0,0):=hurwitz_frame_row_nonzero g
  obtain ⟨a,b⟩:=coords_identity _ _ _ _ (det_one g) (radius_pos nz).ne'
  apply Subtype.ext
  change (hurwitzRealFrame ((g 1 0,g 1 1),hurwitzFrameAbscissa g)).1=g.1
  rw [hurwitz_frame_matrix nz]
  apply Matrix.ext
  intro i j;fin_cases i <;> fin_cases j
  · exact a
  · exact b
  · rfl
  · rfl

theorem hurwitz_frame_coordinates_real (z:HurwitzFramePoint) (nz:z.1≠(0,0)):
    hurwitzFrameCoords (hurwitzRealFrame z)=z:=by
  obtain ⟨⟨c,d⟩,x⟩:=z
  have n:(c,d)≠(0,0):=nz
  let G:=hurwitzRealFrame ((c,d),x)
  have eq:=hurwitz_frame_matrix (x:=x) n
  change ((G.1 1 0,G.1 1 1),(G.1 0 0*G.1 1 0+G.1 0 1*G.1 1 1)/((G.1 1 0)^2+(G.1 1 1)^2))=_
  change G.1=_ at eq
  rw [eq]
  apply Prod.ext
  · rfl
  · change ((d/(c^2+d^2)+x*c)*c+(-c/(c^2+d^2)+x*d)*d)/(c^2+d^2)=x
    field_simp [(radius_pos n).ne'];ring

theorem hurwitz_frame_coords_measurable:Measurable hurwitzFrameCoords:=by
  unfold hurwitzFrameCoords hurwitzFrameAbscissa hurwitzFrameRow
  have entry (i j:Fin 2):Continuous (fun g:SL(2,ℝ)=>g i j):=
    (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)
  fun_prop (disch:=first | exact (entry ..).measurable)

theorem hurwitz_frame_measurable:Measurable hurwitzRealFrame:=by
  have entr (i j:Fin 2):Measurable (fun z:HurwitzFramePoint=>hurwitzRealFrame z i j):=by
    let f:=fun z:HurwitzFramePoint=>!![z.1.2/(z.1.1^2+z.1.2^2)+z.2*z.1.1,-z.1.1/(z.1.1^2+z.1.2^2)+z.2*z.1.2;z.1.1,z.1.2]
    have eq:(fun z:HurwitzFramePoint=>hurwitzRealFrame z i j)=fun z=>if z.1=(0,0) then (1:Matrix (Fin 2) (Fin 2) ℝ) i j else f z i j:=by
      funext z;rcases z with ⟨⟨c,d⟩,x⟩;by_cases l:(c,d)=(0,0) <;> simp [hurwitzRealFrame,l,f]
    rw [eq];apply Measurable.ite (measurable_fst (measurableSet_singleton _)) measurable_const
    fin_cases i <;> fin_cases j <;> dsimp [f] <;> fun_prop
  have mat:Measurable (fun z:HurwitzFramePoint=>(hurwitzRealFrame z:Matrix (Fin 2) (Fin 2) ℝ)):=
    Measurable.of_eval (fun i=>Measurable.of_eval (fun j=>entr i j))
  apply Measurable.subtype_mk
  exact mat

end YoungWu
end

-- HeckeRightFrame
section
open Real Matrix MeasureTheory Set
open scoped MatrixGroups Classical ENNReal YoungWu.HurwitzOrbit
namespace YoungWu

noncomputable def hurwitzRealHaar : Measure SL(2,ℝ) := Measure.map hurwitzRealFrame volume

noncomputable def hurwitzRowRight (A:SL(2,ℝ)) (v:ℝ×ℝ):ℝ×ℝ:=
  (v.1*A 0 0+v.2*A 1 0,v.1*A 0 1+v.2*A 1 1)

theorem hurwitz_frame_row_mul (g A:SL(2,ℝ)):
    hurwitzFrameRow (g*A)=hurwitzRowRight A (hurwitzFrameRow g):=by
  change ((g.1*A.1) 1 0,(g.1*A.1) 1 1)=_
  simp only [hurwitzRowRight,hurwitzFrameRow,Matrix.mul_apply,Fin.sum_univ_two]

theorem hurwitz_row_right_preserving (A:SL(2,ℝ)):MeasurePreserving (hurwitzRowRight A) volume volume:=by
  let L:=Matrix.toLin' A.1.transpose
  have hp:MeasurePreserving L volume volume:=by
    refine ⟨L.continuous_of_finiteDimensional.measurable,?_⟩
    have det:A.1.transpose.det=1:=A.1.det_transpose.trans A.property
    simpa only [det,inv_one,abs_one,ENNReal.ofReal_one,one_smul] using
      Real.map_matrix_volume_pi_eq_smul_volume_pi (M:=A.1.transpose) (by rw [det];norm_num)
  have H:=(volume_preserving_finTwoArrow ℝ).comp (hp.comp (volume_preserving_finTwoArrow ℝ).symm)
  convert H using 1
  funext v
  change (_,_)=(A.1.transpose.mulVec ![v.1,v.2] 0,A.1.transpose.mulVec ![v.1,v.2] 1)
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.transpose_apply]
  apply Prod.ext <;> dsimp <;> ring

noncomputable def hurwitzFrameShift (A:SL(2,ℝ)) (v:ℝ×ℝ):ℝ:=
  hurwitzFrameAbscissa (hurwitzRealFrame (v,0)*A)

theorem hurwitz_frame_shift_measurable (A:SL(2,ℝ)):Measurable (hurwitzFrameShift A):=by
  have ab:Measurable hurwitzFrameAbscissa:=measurable_snd.comp hurwitz_frame_coords_measurable
  exact ab.comp ((hurwitz_frame_measurable.comp (measurable_id.prodMk measurable_const)).mul_const A)

noncomputable def hurwitzRightCoordinates (A:SL(2,ℝ)) (z:HurwitzFramePoint):HurwitzFramePoint:=
  (hurwitzRowRight A z.1,z.2+hurwitzFrameShift A z.1)

theorem hurwitz_right_coords_preserving (A:SL(2,ℝ)):
    MeasurePreserving (hurwitzRightCoordinates A) volume volume:=by
  exact (hurwitz_row_right_preserving A).skew_product (g:=fun v x=>x+hurwitzFrameShift A v)
    (measurable_snd.add ((hurwitz_frame_shift_measurable A).comp measurable_fst))
    (Filter.Eventually.of_forall fun v=>(measurePreserving_add_right volume (hurwitzFrameShift A v)).map_eq)

theorem hurwitz_frame_coordinate_action (A:SL(2,ℝ)) (v:ℝ×ℝ) (x:ℝ) (nv:v≠(0,0)):
    hurwitzFrameCoords (hurwitzRealFrame (v,x)*A)=hurwitzRightCoordinates A (v,x):=by
  rcases v with ⟨c,d⟩
  let G:=hurwitzRealFrame ((c,d),x)
  let G₀:=hurwitzRealFrame ((c,d),0)
  let R:=hurwitzRowRight A (c,d)
  have eq:=hurwitz_frame_matrix (x:=x) nv
  have eq₀:=hurwitz_frame_matrix (x:=0) nv
  change G.1=_ at eq
  change G₀.1=_ at eq₀
  have rowX:hurwitzFrameRow G=(c,d):=congrArg Prod.fst (hurwitz_frame_coordinates_real ((c,d),x) nv)
  have row0:hurwitzFrameRow G₀=(c,d):=congrArg Prod.fst (hurwitz_frame_coordinates_real ((c,d),0) nv)
  have rx:hurwitzFrameRow (G*A)=R:=by rw [hurwitz_frame_row_mul,rowX]
  have r0:hurwitzFrameRow (G₀*A)=R:=by rw [hurwitz_frame_row_mul,row0]
  have n:R≠(0,0):=rx ▸ hurwitz_frame_row_nonzero (G*A)
  have rr:R.1^2+R.2^2≠0:=by
    intro h;apply n;ext <;> nlinarith only [h,sq_nonneg R.1,sq_nonneg R.2]
  have row_top (j:Fin 2):(G*A).1 0 j=(G₀*A).1 0 j+x*(G*A).1 1 j:=by
    change (G.1*A.1) 0 j=(G₀.1*A.1) 0 j+x*(G.1*A.1) 1 j
    rw [eq,eq₀];simp only [Matrix.mul_apply,Fin.sum_univ_two]
    dsimp;ring
  apply Prod.ext rx
  change ((G*A).1 0 0*(hurwitzFrameRow (G*A)).1+(G*A).1 0 1*(hurwitzFrameRow (G*A)).2)/
    ((hurwitzFrameRow (G*A)).1^2+(hurwitzFrameRow (G*A)).2^2)=x+
    ((G₀*A).1 0 0*(hurwitzFrameRow (G₀*A)).1+(G₀*A).1 0 1*(hurwitzFrameRow (G₀*A)).2)/
      ((hurwitzFrameRow (G₀*A)).1^2+(hurwitzFrameRow (G₀*A)).2^2)
  rw [rx,r0,row_top 0,row_top 1]
  rw [show (G*A).1 1 0=R.1 from congrArg Prod.fst rx,show (G*A).1 1 1=R.2 from congrArg Prod.snd rx]
  field_simp [rr];ring

theorem hurwitz_real_haar_right (A:SL(2,ℝ)):MeasurePreserving (fun g:SL(2,ℝ)=>g*A) hurwitzRealHaar hurwitzRealHaar:=by
  have m:Measurable (fun g:SL(2,ℝ)=>g*A):=measurable_id.mul_const A
  refine ⟨m,?_⟩
  unfold hurwitzRealHaar
  rw [Measure.map_map m hurwitz_frame_measurable]
  have ae:∀ᵐ z:HurwitzFramePoint ∂volume,z.1≠(0,0):=
    (Measure.quasiMeasurePreserving_fst (μ:=volume) (ν:=volume)).ae (show ∀ᵐ v:ℝ×ℝ ∂volume,v≠(0,0) by simp [ae_iff])
  have eq:(fun g:SL(2,ℝ)=>g*A) ∘ hurwitzRealFrame =ᵐ[volume] hurwitzRealFrame ∘ hurwitzRightCoordinates A:=by
    filter_upwards [ae] with z nz
    exact (hurwitz_real_frame_coordinates (hurwitzRealFrame z*A)).symm.trans
      (congrArg hurwitzRealFrame (hurwitz_frame_coordinate_action A z.1 z.2 nz))
  rw [Measure.map_congr eq,←Measure.map_map hurwitz_frame_measurable (hurwitz_right_coords_preserving A).measurable,
    (hurwitz_right_coords_preserving A).map_eq]

end YoungWu
end

-- HeckeHaarMatrixChart
section
open Real Matrix MeasureTheory Set
open scoped MatrixGroups Classical ENNReal YoungWu.HurwitzOrbit
namespace YoungWu

noncomputable def hurwitzMatrixChart (v:ℝ×ℝ) (b:ℝ):SL(2,ℝ):=
  hurwitzRealFrame (v,(b+v.1/(v.1^2+v.2^2))/v.2)

theorem hurwitz_matrix_chart_measurable:Measurable (Function.uncurry hurwitzMatrixChart):=by
  apply hurwitz_frame_measurable.comp
  fun_prop

theorem hurwitz_matrix_chart_basic (b c d:ℝ) (nd:d≠0):
    hurwitzMatrixChart (c,d) b=hurwitzHaarRowChart b c d nd:=by
  have nz:(c,d)≠(0,0):=fun e=>nd (congrArg Prod.snd e)
  have rr:c^2+d^2≠0:=by nlinarith only [sq_pos_of_ne_zero nd,sq_nonneg c]
  apply Subtype.ext
  unfold hurwitzMatrixChart
  rw [hurwitz_frame_matrix nz]
  apply Matrix.ext;intro i j
  fin_cases i <;> fin_cases j <;> dsimp [hurwitzHaarRowChart] <;> field_simp <;> ring

private theorem chart_frame (c d x:ℝ) (nd:d≠0):
    hurwitzRealFrame ((c,d),x)=hurwitzMatrixChart (c,d) (x*d-c/(c^2+d^2)):=by
  unfold hurwitzMatrixChart;dsimp only
  rw [sub_add_cancel,mul_div_cancel_right₀ x nd]

private theorem frame_slice (F:SL(2,ℝ)→ℝ≥0∞) (mf:Measurable F) (c d:ℝ) (hd:d≠0):
    (∫⁻x:ℝ,F (hurwitzRealFrame ((c,d),x)))=
      ENNReal.ofReal (abs d⁻¹) *(∫⁻b:ℝ,F (hurwitzMatrixChart (c,d) b)):=by
  let K:=fun b:ℝ=>F (hurwitzMatrixChart (c,d) b)
  have mk:Measurable K:=mf.comp (hurwitz_matrix_chart_measurable.comp (measurable_const.prodMk measurable_id))
  let u:= -c/(c^2+d^2)
  have comp:∀x:ℝ,F (hurwitzRealFrame ((c,d),x))=K (x*d+u):=by
    intro x;rw [chart_frame c d x hd];dsimp only [K,u];rw [neg_div,sub_eq_add_neg]
  simp_rw [comp]
  have me:Measurable (fun t:ℝ=>K (t+u)):=mk.comp (measurable_id.add_const u)
  have mx:Measurable (fun x:ℝ=>x*d):=measurable_id.mul_const d
  have hl:=lintegral_map (μ:=(volume:Measure ℝ)) me mx
  change (∫⁻t:ℝ,K (t+u) ∂Measure.map (fun x:ℝ=>x*d) volume)=∫⁻x:ℝ,K (x*d+u) at hl
  rw [←hl,Real.map_volume_mul_right hd,
    lintegral_smul_measure,lintegral_add_right_eq_self]
  rfl

theorem hurwitz_real_haar_lintegral (F:SL(2,ℝ)→ℝ≥0∞) (mf:Measurable F):
    (∫⁻g,F g ∂hurwitzRealHaar)=
      ∫⁻d:ℝ,∫⁻c:ℝ,ENNReal.ofReal (abs d⁻¹) *(∫⁻b:ℝ,F (hurwitzMatrixChart (c,d) b)):=by
  unfold hurwitzRealHaar
  rw [lintegral_map mf hurwitz_frame_measurable]
  have f:Measurable (fun z:HurwitzFramePoint=>F (hurwitzRealFrame z)):=mf.comp hurwitz_frame_measurable
  rw [show (volume:Measure HurwitzFramePoint)=volume.prod volume from rfl,lintegral_prod _ f.aemeasurable]
  have m:Measurable (fun v:ℝ×ℝ=>∫⁻x:ℝ,F (hurwitzRealFrame (v,x))):=f.lintegral_prod_right'
  rw [show (volume:Measure (ℝ×ℝ))=volume.prod volume from rfl,lintegral_prod_symm _ m.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [show ∀ᵐ d:ℝ ∂volume,d≠0 by simp [ae_iff]] with d hd
  exact lintegral_congr (fun c=>frame_slice F mf c d hd)

end YoungWu
end

-- HeckeHaarInvariant
section
open Real Matrix MeasureTheory Set
open scoped MatrixGroups Classical ENNReal YoungWu.HurwitzOrbit
namespace YoungWu

theorem hurwitz_frame_push_coords:Measure.map hurwitzFrameCoords hurwitzRealHaar=volume:=by
  unfold hurwitzRealHaar
  rw [Measure.map_map hurwitz_frame_coords_measurable hurwitz_frame_measurable]
  have nz:∀ᵐ z:HurwitzFramePoint ∂volume,z.1≠(0,0):=
    (Measure.quasiMeasurePreserving_fst (μ:=volume) (ν:=volume)).ae
      (show ∀ᵐ v:ℝ×ℝ ∂volume,v≠(0,0) by simp [ae_iff])
  have eq:hurwitzFrameCoords ∘ hurwitzRealFrame =ᵐ[volume] id:=by
    filter_upwards [nz] with z h using hurwitz_frame_coordinates_real z h
  rw [Measure.map_congr eq,Measure.map_id]

instance hurwitzRealHaarSigmaFinite:SigmaFinite hurwitzRealHaar:=by
  have sf : SigmaFinite (Measure.map hurwitzFrameCoords hurwitzRealHaar):=by rw [hurwitz_frame_push_coords];infer_instance
  exact SigmaFinite.of_map hurwitzRealHaar hurwitz_frame_coords_measurable.aemeasurable sf

theorem hurwitz_transpose_measurable:Measurable (Matrix.SpecialLinearGroup.transpose (n:=Fin 2) (R:=ℝ)):=by
  apply Measurable.subtype_mk
  apply Measurable.of_eval;intro i;apply Measurable.of_eval;intro j
  exact (measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_subtype_coe)

theorem hurwitz_transpose_chart (b c d:ℝ) (hd:d≠0):
    (hurwitzMatrixChart (c,d) b).transpose=hurwitzMatrixChart (b,d) c:=by
  rw [hurwitz_matrix_chart_basic b c d hd,hurwitz_matrix_chart_basic c b d hd]
  apply Subtype.ext;apply Matrix.ext;intro i j;fin_cases i <;> fin_cases j <;> simp [hurwitzHaarRowChart,Matrix.SpecialLinearGroup.transpose,mul_comm]

theorem hurwitz_real_haar_transpose:
    MeasurePreserving Matrix.SpecialLinearGroup.transpose hurwitzRealHaar hurwitzRealHaar:=by
  refine ⟨hurwitz_transpose_measurable,?_⟩
  apply Measure.ext_of_lintegral;intro F mf
  rw [lintegral_map mf hurwitz_transpose_measurable,hurwitz_real_haar_lintegral (fun g=>F g.transpose) (mf.comp hurwitz_transpose_measurable),hurwitz_real_haar_lintegral F mf]
  apply lintegral_congr_ae
  filter_upwards [show ∀ᵐ d:ℝ ∂volume,d≠0 by simp [ae_iff]] with d hd
  simp_rw [hurwitz_transpose_chart _ _ d hd]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  let f:=fun z:ℝ×ℝ=>F (hurwitzMatrixChart (z.1,d) z.2)
  have me:Measurable f:=mf.comp (hurwitz_matrix_chart_measurable.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))
  exact (lintegral_prod_symm (μ:=(volume:Measure ℝ)) (ν:=volume) f me.aemeasurable).symm.trans (lintegral_prod f me.aemeasurable)

instance hurwitz_real_haar_left_invariant:hurwitzRealHaar.IsMulLeftInvariant:=by
  constructor;intro A
  have p:=hurwitz_real_haar_transpose.comp ((hurwitz_real_haar_right A.transpose).comp hurwitz_real_haar_transpose)
  convert p.map_eq using 2
  funext g;apply Subtype.ext
  change A.1*g.1=(g.1.transpose*A.1.transpose).transpose
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose]

end YoungWu
end

-- HeckeFrameDomain
section
open Real Matrix MeasureTheory Set
open scoped MatrixGroups Classical ENNReal UpperHalfPlane YoungWu.HurwitzOrbit Pointwise
namespace YoungWu

noncomputable def hurwitzFrameBase (g:SL(2,ℝ)):UpperHalfPlane:=g • UpperHalfPlane.I

theorem hurwitz_frame_base_measurable:Measurable hurwitzFrameBase:=
  (show Continuous hurwitzFrameBase from continuous_id.smul continuous_const).measurable

theorem hurwitz_frame_base_coordinates (g:SL(2,ℝ)):
    (hurwitzFrameBase g).re=hurwitzFrameAbscissa g ∧
    (hurwitzFrameBase g).im=1/((g 1 0)^2+(g 1 1)^2):=by
  have h:=UpperHalfPlane.coe_specialLinearGroup_apply g UpperHalfPlane.I
  have hdet:g 0 0*g 1 1-g 0 1*g 1 0=1:=by simpa only [Matrix.det_fin_two] using g.property
  change (↑(hurwitzFrameBase g):ℂ).re=_ ∧ (↑(hurwitzFrameBase g):ℂ).im=_
  rw [show (↑(hurwitzFrameBase g):ℂ)=_ from h]
  simp only [Algebra.algebraMap_self_apply,UpperHalfPlane.coe_I,Complex.div_re,Complex.div_im,
    Complex.add_re,Complex.add_im,Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.normSq_apply,zero_add,add_zero,neg_zero,hurwitzFrameAbscissa]
  constructor
  · ring
  · calc
      _=(g 0 0*g 1 1-g 0 1*g 1 0)/((g 1 0)^2+(g 1 1)^2):=by ring
      _=_:=by rw [hdet]

theorem hurwitz_frame_base_action (γ:SL(2,ℤ)) (g:SL(2,ℝ)):
    hurwitzFrameBase (γ • g)=γ • hurwitzFrameBase g:=by
  change (hurwitzIntegralModularEmbedding γ*g) • UpperHalfPlane.I=_
  rw [mul_smul];let z:=hurwitzFrameBase g
  change hurwitzIntegralModularEmbedding γ • z=γ • z
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply (hurwitzIntegralModularEmbedding γ) z,UpperHalfPlane.coe_specialLinearGroup_apply γ z]
  have e (i j:Fin 2):(hurwitzIntegralModularEmbedding γ) i j=(γ i j:ℝ):=rfl
  simp [e,algebraMap_int_eq]

private theorem entry_cont (i j:Fin 2):Continuous (fun g:SL(2,ℝ)=>g i j):=(continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

def hurwitzFrameHalf: Set SL(2,ℝ):={g | 0<g 1 1}
noncomputable def hurwitzFrameDomain:Set SL(2,ℝ):=hurwitzFrameBase ⁻¹' ModularGroup.fdo ∩ hurwitzFrameHalf

theorem hurwitz_frame_domain_measurable:MeasurableSet hurwitzFrameDomain:=by
  apply (ModularGroup.isOpen_fdo.measurableSet.preimage hurwitz_frame_base_measurable).inter
  exact (isOpen_lt continuous_const (entry_cont 1 1)).measurableSet

private theorem ae_good_x (y:ℝ):∀ᵐ x:ℝ ∂volume, |x|≠1/2 ∧ x^2+y^2≠1:=by
  have ex (a:ℝ):∀ᵐ x:ℝ ∂volume,x≠a:=by simp [ae_iff]
  filter_upwards [ex (1/2),ex (-(1/2)),ex (sqrt (1-y^2)),ex (-sqrt (1-y^2))] with x h1 h2 h3 h4
  constructor
  · intro hx;rcases le_or_gt 0 x with l|l
    · exact h1 ((abs_of_nonneg l).symm.trans hx)
    · rw [abs_of_neg l] at hx;apply h2;linarith
  · intro hx
    have e:x^2=(sqrt (1-y^2))^2:=by rw [sq_sqrt (by nlinarith only [hx,sq_nonneg x])];linarith
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ e with h|h
    · exact h3 h
    · exact h4 h

private theorem ae_good_frame:∀ᵐ g:SL(2,ℝ) ∂hurwitzRealHaar,
    g 1 1≠0 ∧ hurwitzFrameBase g∉ModularGroup.fd \ ModularGroup.fdo:=by
  let P:=fun g:SL(2,ℝ)=>g 1 1≠0 ∧ hurwitzFrameBase g∉ModularGroup.fd \ ModularGroup.fdo
  have mP:MeasurableSet {g|P g}:=by
    change MeasurableSet ({g:SL(2,ℝ)|g 1 1≠0} ∩ (hurwitzFrameBase ⁻¹' (ModularGroup.fd \ ModularGroup.fdo))ᶜ)
    apply MeasurableSet.inter _ (((ModularGroup.isClosed_fd.measurableSet.diff ModularGroup.isOpen_fdo.measurableSet).preimage hurwitz_frame_base_measurable).compl)
    exact (isOpen_ne_fun (entry_cont 1 1) continuous_const).measurableSet
  change ∀ᵐ g ∂Measure.map hurwitzRealFrame volume,P g
  apply (ae_map_iff hurwitz_frame_measurable.aemeasurable mP).mpr
  change ∀ᵐ z ∂(volume:Measure (ℝ×ℝ)).prod (volume:Measure ℝ),P (hurwitzRealFrame z)
  apply (Measure.ae_prod_iff_ae_ae (mP.preimage hurwitz_frame_measurable)).mpr
  have hD:∀ᵐ v:ℝ×ℝ ∂volume,v.2≠0:=(Measure.quasiMeasurePreserving_snd (μ:=volume) (ν:=volume)).ae (show ∀ᵐ d:ℝ ∂volume,d≠0 by simp [ae_iff])
  filter_upwards [hD] with v hd
  have nv:v≠(0,0):=fun e=>hd (congrArg Prod.snd e)
  let y:=1/(v.1^2+v.2^2)
  filter_upwards [ae_good_x y] with x hx
  let g:=hurwitzRealFrame (v,x)
  have he:=hurwitz_frame_coordinates_real (v,x) nv
  have hc:hurwitzFrameRow g=v:=congrArg Prod.fst he
  have ab:hurwitzFrameAbscissa g=x:=congrArg Prod.snd he
  have hbase:=hurwitz_frame_base_coordinates g
  have re:(hurwitzFrameBase g).re=x:=hbase.1.trans ab
  have im:(hurwitzFrameBase g).im=y:=by
    change _=1/(v.1^2+v.2^2);rw [hbase.2,show g 1 0=v.1 from congrArg Prod.fst hc,show g 1 1=v.2 from congrArg Prod.snd hc]
  refine ⟨?_,?_⟩
  · change g 1 1≠0;rw [show g 1 1=v.2 from congrArg Prod.snd hc];exact hd
  rintro ⟨⟨a,b⟩,out⟩;apply out
  change 1≤Complex.normSq (hurwitzFrameBase g:ℂ) at a
  change |(hurwitzFrameBase g).re|≤1/2 at b
  change 1<Complex.normSq (hurwitzFrameBase g:ℂ) ∧ |(hurwitzFrameBase g).re|<1/2
  have norm:Complex.normSq (hurwitzFrameBase g:ℂ)=x^2+y^2:=by
    change (hurwitzFrameBase g).re*(hurwitzFrameBase g).re+(hurwitzFrameBase g).im*(hurwitzFrameBase g).im=_
    rw [re,im];ring
  rw [norm] at a ⊢;rw [re] at b ⊢
  exact ⟨lt_of_le_of_ne a hx.2.symm,lt_of_le_of_ne b hx.1⟩

private theorem neg_one_frame (g:SL(2,ℝ)): (-1:SL(2,ℤ)) • g= -g:=by
  have E:hurwitzIntegralModularEmbedding (-1:SL(2,ℤ))=(-1:SL(2,ℝ)):=by
    apply Subtype.ext;apply Matrix.ext;intro i j
    fin_cases i <;> fin_cases j <;> norm_num [hurwitzIntegralModularEmbedding,Matrix.SpecialLinearGroup.map,Matrix.one_apply]
  change hurwitzIntegralModularEmbedding (-1:SL(2,ℤ))*g= -g
  rw [E,neg_mul,one_mul]

theorem hurwitz_frame_fundamental_domain:
    IsFundamentalDomain (SL(2,ℤ)) hurwitzFrameDomain hurwitzRealHaar:=by
  have mp (γ:SL(2,ℤ)):MeasurePreserving (fun g:SL(2,ℝ)=>γ • g) hurwitzRealHaar hurwitzRealHaar:=
    measurePreserving_mul_left hurwitzRealHaar (hurwitzIntegralModularEmbedding γ)
  apply IsFundamentalDomain.mk'' hurwitz_frame_domain_measurable.nullMeasurableSet ?_ ?_ (fun γ=>(mp γ).quasiMeasurePreserving)
  · have good:∀ᵐ g:SL(2,ℝ) ∂hurwitzRealHaar,∀γ:SL(2,ℤ),
        (γ • g) 1 1≠0 ∧ hurwitzFrameBase (γ • g)∉ModularGroup.fd \ ModularGroup.fdo:=
      ae_all_iff.mpr (fun γ=>(mp γ).quasiMeasurePreserving.ae ae_good_frame)
    filter_upwards [good] with g hg
    obtain ⟨γ,w⟩:=ModularGroup.exists_smul_mem_fd (hurwitzFrameBase g)
    have op:hurwitzFrameBase (γ • g)∈ModularGroup.fdo:=by
      by_contra out;apply (hg γ).2;exact ⟨(hurwitz_frame_base_action γ g) ▸ w,out⟩
    rcases lt_or_gt_of_ne (hg γ).1 with neg|pos
    · refine ⟨(-1:SL(2,ℤ))*γ,?_⟩
      rw [mul_smul]
      refine ⟨?_,?_⟩
      · change hurwitzFrameBase ((-1:SL(2,ℤ)) • (γ • g))∈ModularGroup.fdo
        rw [hurwitz_frame_base_action (-1:SL(2,ℤ))];simpa using op
      · rw [neg_one_frame];exact neg_pos.mpr neg
    · exact ⟨γ,op,pos⟩
  · intro γ ng
    apply Disjoint.aedisjoint;apply Set.disjoint_left.mpr
    rintro _ ⟨g,hg,rfl⟩ hγ
    have a:hurwitzFrameBase g∈ModularGroup.fdo:=hg.1
    have b:γ • hurwitzFrameBase g∈ModularGroup.fdo:=(hurwitz_frame_base_action γ g) ▸ hγ.1
    rcases ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo a b with h|h
    · exact ng h
    · subst γ
      have hp:0<g 1 1:=hg.2
      have hm:0<((-1:SL(2,ℤ)) • g) 1 1:=hγ.2
      rw [neg_one_frame] at hm
      exact (not_lt_of_ge hp.le) (neg_pos.mp hm)

end YoungWu
end

-- HeckeFrameProbability
section
open Real Matrix MeasureTheory Set
open scoped MatrixGroups Classical ENNReal UpperHalfPlane YoungWu.HurwitzOrbit
namespace YoungWu

private theorem vert (x:ℝ) (hx:|x|<1/2):0<sqrt (1-x^2):=by
  apply sqrt_pos.mpr
  have b:=abs_lt.mp hx
  nlinarith only [mul_nonneg (sub_nonneg.mpr b.2.le) (sub_nonneg.mpr b.1.le)]
private theorem domain_fiber (x:ℝ) (v:ℝ×ℝ) (nv:v≠(0,0)):
    hurwitzRealFrame (v,x)∈hurwitzFrameDomain ↔ |x|<1/2 ∧ v∈hurwitzDiskPlus (1/sqrt (1-x^2)):=by
  let g:=hurwitzRealFrame (v,x)
  have co:=hurwitz_frame_coordinates_real (v,x) nv
  have row:hurwitzFrameRow g=v:=congrArg Prod.fst co
  have ab:hurwitzFrameAbscissa g=x:=congrArg Prod.snd co
  let s:=v.1^2+v.2^2
  have sp:0<s:=by
    by_contra! h;apply nv;apply Prod.ext <;> dsimp [s] at h ⊢ <;> nlinarith only [h,sq_nonneg v.1,sq_nonneg v.2]
  have base:=hurwitz_frame_base_coordinates g
  have re:(hurwitzFrameBase g).re=x:=base.1.trans ab
  have im:(hurwitzFrameBase g).im=1/s:=by rw [base.2,show g 1 0=v.1 from congrArg Prod.fst row,show g 1 1=v.2 from congrArg Prod.snd row]
  have norm:Complex.normSq (hurwitzFrameBase g:ℂ)=x^2+(1/s)^2:=by
    change (hurwitzFrameBase g).re*(hurwitzFrameBase g).re+(hurwitzFrameBase g).im*(hurwitzFrameBase g).im=_;rw [re,im];ring
  change (1<Complex.normSq (hurwitzFrameBase g:ℂ) ∧ |(hurwitzFrameBase g).re|<1/2) ∧ 0<g 1 1 ↔ _ ∧ s<_ ∧ 0<v.2
  rw [norm,re,show g 1 1=v.2 from congrArg Prod.snd row]
  by_cases hx:|x|<1/2
  · have t:=vert x hx
    have eq:1<x^2+(1/s)^2 ↔ s<1/sqrt (1-x^2):=by
      rw [lt_div_iff₀ t]
      have a:1<x^2+(1/s)^2 ↔ sqrt (1-x^2)<1/s:=by
        rw [←sq_lt_sq₀ t.le (by positivity),sq_sqrt (sqrt_pos.mp t).le];constructor <;> intro h <;> linarith
      rw [a,lt_div_iff₀ sp,mul_comm]
    exact ⟨fun h=>⟨hx,eq.mp h.1.1,h.2⟩,fun h=>⟨⟨eq.mpr h.2.1,hx⟩,h.2.2⟩⟩
  · exact ⟨fun h=>False.elim (hx h.1.2),fun h=>False.elim (hx h.1)⟩

private theorem chart_marginal (x:ℝ):
    volume ((fun v:ℝ×ℝ=>(v,x)) ⁻¹' (hurwitzRealFrame ⁻¹' hurwitzFrameDomain))=
    (Ioo (-(1/2):ℝ) (1/2)).indicator (fun x:ℝ=>ENNReal.ofReal ((π/2)*(1/sqrt (1-x^2)))) x:=by
  by_cases hx:|x|<1/2
  · rw [indicator_of_mem (abs_lt.mp hx)]
    have eq:((fun v:ℝ×ℝ=>(v,x)) ⁻¹' (hurwitzRealFrame ⁻¹' hurwitzFrameDomain)) =ᵐ[volume] hurwitzDiskPlus (1/sqrt (1-x^2)):=by
      filter_upwards [show ∀ᵐ v:ℝ×ℝ ∂volume,v≠(0,0) by simp [ae_iff]] with v nv
      exact (domain_fiber x v nv).trans (and_iff_right hx)
    rw [measure_congr eq,hurwitz_half_disk_volume (one_div_pos.mpr (vert x hx))]
    congr 1;ring
  · rw [indicator_of_notMem (fun h=>hx (abs_lt.mpr h))]
    have eq:((fun v:ℝ×ℝ=>(v,x)) ⁻¹' (hurwitzRealFrame ⁻¹' hurwitzFrameDomain)) =ᵐ[volume] ∅:=by
      filter_upwards [show ∀ᵐ v:ℝ×ℝ ∂volume,v≠(0,0) by simp [ae_iff]] with v nv
      change _ ↔ False
      exact iff_false_intro (fun h=>hx ((domain_fiber x v nv).mp h).1)
    rw [measure_congr eq,measure_empty]

private theorem section_integral:
    (∫ x:ℝ in Ioo (-(1/2):ℝ) (1/2),1/sqrt (1-x^2))=π/3:=by
  have c:ContinuousOn (fun x:ℝ=>1/sqrt (1-x^2)) (uIcc (-(1/2):ℝ) (1/2)):=by
    apply continuousOn_const.div (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).continuousOn
    intro x hx;rw [uIcc_of_le (by norm_num)] at hx
    apply ne_of_gt;apply sqrt_pos.mpr
    change 0<1-x^2
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1)]
  have dv (x:ℝ) (hx:x∈uIcc (-(1/2):ℝ) (1/2)):HasDerivAt arcsin (1/sqrt (1-x^2)) x:=by
    rw [uIcc_of_le (by norm_num)] at hx;exact hasDerivAt_arcsin (by linarith only [hx.1]) (by linarith only [hx.2])
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,←intervalIntegral.integral_of_le (by norm_num:(-(1/2):ℝ)≤1/2),
    intervalIntegral.integral_eq_sub_of_hasDerivAt dv c.intervalIntegrable,arcsin_neg]
  have eq:arcsin (1/2)=π/6:=by rw [←sin_pi_div_six];exact arcsin_sin (by linarith only [pi_pos]) (by linarith only [pi_pos])
  rw [eq];ring

theorem hurwitz_real_frame_covolume:hurwitzRealHaar hurwitzFrameDomain=ENNReal.ofReal (π^2/6):=by
  rw [hurwitzRealHaar,Measure.map_apply hurwitz_frame_measurable hurwitz_frame_domain_measurable,
    show (volume:Measure HurwitzFramePoint)=volume.prod volume from rfl,
    Measure.prod_apply_symm (hurwitz_frame_domain_measurable.preimage hurwitz_frame_measurable)]
  simp_rw [chart_marginal]
  rw [lintegral_indicator measurableSet_Ioo]
  let f:=fun x:ℝ=>(π/2)*(1/sqrt (1-x^2))
  have c:ContinuousOn f (Icc (-(1/2):ℝ) (1/2)):=by
    apply continuousOn_const.mul
    apply continuousOn_const.div (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).continuousOn
    intro x hx;apply ne_of_gt;apply sqrt_pos.mpr
    change 0<1-x^2
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1)]
  have hi:IntegrableOn f (Ioo (-(1/2):ℝ) (1/2)):= (c.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hn:∀ᵐ x ∂volume.restrict (Ioo (-(1/2):ℝ) (1/2)),0≤f x:=Filter.Eventually.of_forall (fun x=>by dsimp [f];positivity)
  change (∫⁻x in Ioo (-(1/2):ℝ) (1/2),ENNReal.ofReal (f x))=_
  rw [←ofReal_integral_eq_lintegral_ofReal hi hn]
  dsimp [f];rw [integral_const_mul,section_integral];congr 1;ring

noncomputable def hurwitzProbabilityHaar:Measure SL(2,ℝ):=ENNReal.ofReal (6/π^2) • hurwitzRealHaar

theorem hurwitz_probability_domain:hurwitzProbabilityHaar hurwitzFrameDomain=1:=by
  rw [hurwitzProbabilityHaar,smul_apply,smul_eq_mul,hurwitz_real_frame_covolume,←ENNReal.ofReal_mul (by positivity)]
  rw [show 6/π^2*(π^2/6)=1 by field_simp [pi_ne_zero],ENNReal.ofReal_one]

theorem hurwitz_probability_fundamental:IsFundamentalDomain (SL(2,ℤ)) hurwitzFrameDomain hurwitzProbabilityHaar:=
  hurwitz_frame_fundamental_domain.mono Measure.smul_absolutelyContinuous

end YoungWu
end

-- HeckeHaarBochner
section
open Real Matrix MeasureTheory Set
open scoped MatrixGroups Classical ENNReal YoungWu.HurwitzOrbit
namespace YoungWu

theorem hurwitz_real_haar_integral {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F:SL(2,ℝ)→E) (hi:Integrable F hurwitzRealHaar):
    (∫g,F g ∂hurwitzRealHaar)=
      ∫d:ℝ,∫c:ℝ,(abs d⁻¹) • (∫b:ℝ,F (hurwitzMatrixChart (c,d) b)):=by
  let f:=fun z:HurwitzFramePoint=>F (hurwitzRealFrame z)
  have fi:Integrable f volume:=(integrable_map_measure hi.1 hurwitz_frame_measurable.aemeasurable).mp hi
  rw [hurwitzRealHaar,integral_map hurwitz_frame_measurable.aemeasurable hi.1]
  change (∫z:HurwitzFramePoint,f z ∂volume.prod volume)=_
  rw [integral_prod f fi]
  have vi:Integrable (fun v:ℝ×ℝ=>∫x:ℝ,f (v,x)) (volume.prod volume):=fi.integral_prod_left
  change (∫v:ℝ×ℝ,(∫x:ℝ,f (v,x)) ∂volume.prod volume)=_
  rw [integral_prod_symm _ vi]
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ d:ℝ ∂volume,d≠0 by simp [ae_iff]] with d hd
  apply integral_congr_ae;apply Filter.Eventually.of_forall;intro c
  let K:=fun b:ℝ=>F (hurwitzMatrixChart (c,d) b)
  let u:ℝ:= -c/(c^2+d^2)
  have eq (x:ℝ):f ((c,d),x)=K (x*d+u):=by
    dsimp only [f,K,hurwitzMatrixChart,u]
    rw [neg_div,←sub_eq_add_neg,sub_add_cancel,mul_div_cancel_right₀ x hd]
  simp_rw [eq]
  calc
    (∫x:ℝ,K (x*d+u))=|d⁻¹| • (∫b:ℝ,K (b+u)):=Measure.integral_comp_mul_right (fun b:ℝ=>K (b+u)) d
    _=_:=by rw [integral_add_right_eq_self]

theorem hurwitz_real_haar_integral_pos {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F:SL(2,ℝ)→E) (hi:Integrable F hurwitzRealHaar) (supp:∀g:SL(2,ℝ),g 1 1≤0→F g=0):
    (∫g,F g ∂hurwitzRealHaar)=
      ∫d:ℝ in Ioi 0,∫c:ℝ,d⁻¹ • (∫b:ℝ,F (hurwitzMatrixChart (c,d) b)):=by
  rw [hurwitz_real_haar_integral F hi,←integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ d:ℝ ∂volume,d≠0 by simp [ae_iff]] with d hd
  by_cases h:0<d
  · rw [indicator_of_mem h,abs_of_pos (inv_pos.mpr h)]
  · rw [indicator_of_notMem (show d∉Ioi 0 from h)]
    have van (c b:ℝ):F (hurwitzMatrixChart (c,d) b)=0:=by
      apply supp;rw [hurwitz_matrix_chart_basic b c d hd];exact le_of_not_gt h
    simp only [van,integral_zero,smul_zero]

end YoungWu
end

-- HeckeProbabilityChart
section
open Real Matrix MeasureTheory Set
open scoped MatrixGroups Classical ENNReal YoungWu.HurwitzOrbit
namespace YoungWu

instance hurwitz_probability_left_invariant:hurwitzProbabilityHaar.IsMulLeftInvariant:=by
  unfold hurwitzProbabilityHaar;infer_instance

instance hurwitz_probability_sigma_finite:SigmaFinite hurwitzProbabilityHaar:=by
  change SigmaFinite ((6/π^2).toNNReal • hurwitzRealHaar)
  infer_instance

theorem hurwitz_probability_chart {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F:SL(2,ℝ)→E) (hi:Integrable F hurwitzProbabilityHaar)
    (supp:∀g:SL(2,ℝ),g 1 1≤0→F g=0):
    (∫g,F g ∂hurwitzProbabilityHaar)=(6/π^2:ℝ) •
      (∫d:ℝ in Ioi 0,∫c:ℝ,d⁻¹ • (∫b:ℝ,F (hurwitzMatrixChart (c,d) b))):=by
  have ci:Integrable F hurwitzRealHaar:=(integrable_smul_measure (c:=ENNReal.ofReal (6/π^2)) (by positivity) ENNReal.ofReal_ne_top).mp hi
  rw [hurwitzProbabilityHaar,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),hurwitz_real_haar_integral_pos F ci supp]

end YoungWu
end

-- CompletePrimitiveUnfold
section
open Matrix Real MeasureTheory Finset Set
open scoped Classical MatrixGroups ENNReal
namespace YoungWu
open scoped HurwitzOrbit

theorem hurwitz_modular_row_measurable (v:ℤ×ℤ):Measurable (fun g:SL(2,ℝ)=>hurwitzModularRow g v):=by
  have ev (i j:Fin 2):Measurable (fun g:SL(2,ℝ)=>g.1 i j):=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (show Measurable (fun g:SL(2,ℝ)=>g.1) from measurable_subtype_coe))
  exact (((ev 1 1).const_mul (v.1:ℝ)).add ((ev 0 1).const_mul (v.2:ℝ))).prodMk
    (((ev 1 0).const_mul (v.1:ℝ)).add ((ev 0 0).const_mul (v.2:ℝ)))

private theorem sector_integrable (μ:Measure (SL(2,ℝ))) [μ.IsMulLeftInvariant]
    {D:Set (SL(2,ℝ))} (fd:IsFundamentalDomain (SL(2,ℤ)) D μ)
    {n:ℕ} (np:0<n) (F:(ℝ×ℝ)→(ℝ×ℝ)→ℂ) (me:Measurable (Function.uncurry F))
    (hi:∀r:HurwitzOrbitResidues n,Integrable (fun g:SL(2,ℝ)=>F (hurwitzModularRow g (1,0)) (hurwitzModularRow g (r.val,n))) μ):
    IntegrableOn (fun g:SL(2,ℝ)=>∑'z:HurwitzOrbitColumns n,F (hurwitzModularRow g z.val.1) (hurwitzModularRow g z.val.2)) D μ:=by
  let f (z:HurwitzOrbitColumns n) (g:SL(2,ℝ)):=F (hurwitzModularRow g z.val.1) (hurwitzModularRow g z.val.2)
  have m (z:HurwitzOrbitColumns n):Measurable (f z):=me.comp ((hurwitz_modular_row_measurable _).prodMk (hurwitz_modular_row_measurable _))
  let Φ (r:HurwitzOrbitResidues n) (g:SL(2,ℝ)):=F (hurwitzModularRow g (1,0)) (hurwitzModularRow g (r.val,n))
  let ν:=μ.restrict D
  have HH:(∫⁻g,∑'z:HurwitzOrbitColumns n,‖f z g‖ₑ ∂ν)=∑'r:HurwitzOrbitResidues n,∫⁻g,‖Φ r g‖ₑ ∂μ:=
    hurwitz_primitive_orbits_unfold μ fd np (fun a b=>‖F a b‖ₑ) (fun z=>(m z).eNorm)
  let _ : Finite (HurwitzOrbitResidues n):=Finite.of_injective (fun r:HurwitzOrbitResidues n=>(⟨r.val,r.property.1⟩:Fin n)) (fun a b h=>Subtype.ext (congrArg Fin.val h))
  let _:=Fintype.ofFinite (HurwitzOrbitResidues n)
  have fin:(∑'r:HurwitzOrbitResidues n,∫⁻g,‖Φ r g‖ₑ ∂μ)<⊤:=by
    rw [tsum_fintype];exact (ENNReal.sum_ne_top.mpr (fun r _=>(hi r).2.ne)).lt_top
  refine ⟨?_,?_⟩
  · change AEStronglyMeasurable (fun g:SL(2,ℝ)=>∑'z:HurwitzOrbitColumns n,f z g) ν
    exact (Measurable.tsum m).aestronglyMeasurable
  · change (∫⁻g,‖∑'z:HurwitzOrbitColumns n,f z g‖ₑ ∂ν)<⊤
    exact (lintegral_mono (μ:=ν) (fun g=>eNorm_tsum_le_tsum_eNorm (f:=fun z:HurwitzOrbitColumns n=>f z g))).trans_lt (HH.le.trans_lt fin)

theorem hurwitz_complete_primitive_signed_unfold (μ:Measure (SL(2,ℝ))) [μ.IsMulLeftInvariant]
    {D:Set (SL(2,ℝ))} (fd:IsFundamentalDomain (SL(2,ℤ)) D μ) {T K:ℝ} (k1:1≤K) (big:2*K^2≤T)
    (F:(ℝ×ℝ)→(ℝ×ℝ)→ℂ) (me:Measurable (Function.uncurry F))
    (scope:∀x y,F x y≠0→1/K≤x.1 ∧ x.1≤K ∧ |x.2|≤K ∧ |T*y.1|≤K ∧ 1/K≤y.2/T ∧ y.2/T≤K)
    (hi:∀n∈Finset.Icc 1 ⌈2*T*K^2⌉₊,∀r:HurwitzOrbitResidues n,Integrable
      (fun g:SL(2,ℝ)=>F (hurwitzModularRow g (1,0)) (hurwitzModularRow g (r.val,n))) μ):
    (∫g in D,∑'z:HurwitzAllPrimitiveColumns,F (hurwitzModularRow g z.val.1) (hurwitzModularRow g z.val.2) ∂μ)=
      ∑n∈Finset.Icc 1 ⌈2*T*K^2⌉₊,∑'r:HurwitzOrbitResidues n,∫g,F (hurwitzModularRow g (1,0)) (hurwitzModularRow g (r.val,n)) ∂μ:=by
  let f:=fun (z:(ℤ×ℤ)×(ℤ×ℤ)) (g:SL(2,ℝ))=>F (hurwitzModularRow g z.1) (hurwitzModularRow g z.2)
  have eq (g:SL(2,ℝ)):(∑'z:HurwitzAllPrimitiveColumns,f z.val g)=∑n∈Finset.Icc 1 ⌈2*T*K^2⌉₊,∑'z:HurwitzOrbitColumns n,f z.val g:=
    hurwitz_primitive_rows_partition k1 big g F scope
  change (∫g in D,∑'z:HurwitzAllPrimitiveColumns,f z.val g ∂μ)=_
  simp_rw [eq]
  rw [integral_finsetSum _ (fun n hn=>sector_integrable μ fd (Finset.mem_Icc.mp hn).1 F me (hi n hn))]
  apply sum_congr rfl;intro n hn
  exact hurwitz_primitive_orbits_unfold_complex μ fd (Finset.mem_Icc.mp hn).1 F
    (fun _=>me.comp ((hurwitz_modular_row_measurable _).prodMk (hurwitz_modular_row_measurable _))) (hi n hn)

end YoungWu
end

-- PrimitiveOrbitCompact
section
open Matrix Real MeasureTheory Set
open scoped Classical MatrixGroups
namespace YoungWu
open scoped HurwitzOrbit

private theorem matrix_box (Z:ℝ):IsCompact {g:SL(2,ℝ)|∀i j:Fin 2,g i j∈Set.Icc (-Z) Z}:=by
  let S:Set (Matrix (Fin 2) (Fin 2) ℝ):={A|∀i j,A i j∈Set.Icc (-Z) Z}
  have sc:IsCompact S:=isCompact_pi_infinite (fun i:Fin 2=>isCompact_pi_infinite (fun j:Fin 2=>isCompact_Icc))
  have cl:IsClosed {A:Matrix (Fin 2) (Fin 2) ℝ|A.det=1}:=isClosed_eq continuous_id.matrix_det continuous_const
  exact cl.isClosedEmbedding_subtypeVal.isCompact_preimage sc

theorem hurwitz_primitive_orbit_compact_integrable (μ:Measure (SL(2,ℝ))) [IsFiniteMeasureOnCompacts μ]
    {T K M:ℝ} (k1:1≤K) (big:2*K^2≤T) (F:(ℝ×ℝ)→(ℝ×ℝ)→ℂ)
    (me:Measurable (Function.uncurry F)) (m:∀x y,‖F x y‖≤M)
    (scope:∀x y,F x y≠0→1/K≤x.1 ∧ x.1≤K ∧ |x.2|≤K ∧ |T*y.1|≤K ∧ 1/K≤y.2/T ∧ y.2/T≤K)
    {n:ℕ} (np:0<n) (r:HurwitzOrbitResidues n):
    Integrable (fun g:SL(2,ℝ)=>F (hurwitzModularRow g (1,0)) (hurwitzModularRow g (r.val,n))) μ:=by
  let _ : BorelSpace SL(2,ℝ):=inferInstanceAs (BorelSpace {A:Matrix (Fin 2) (Fin 2) ℝ // A.det=1})
  let f:=fun g:SL(2,ℝ)=>F (hurwitzModularRow g (1,0)) (hurwitzModularRow g (r.val,n))
  have ev (i j:Fin 2):Measurable (fun g:SL(2,ℝ)=>g.1 i j):=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (show Measurable (fun g:SL(2,ℝ)=>g.1) from measurable_subtype_coe))
  have row (v:ℤ×ℤ):Measurable (fun g:SL(2,ℝ)=>hurwitzModularRow g v):=
    (((ev 1 1).const_mul (v.1:ℝ)).add ((ev 0 1).const_mul (v.2:ℝ))).prodMk
      (((ev 1 0).const_mul (v.1:ℝ)).add ((ev 0 0).const_mul (v.2:ℝ)))
  have fm:Measurable f:=me.comp ((row _).prodMk (row _))
  have kp:=zero_lt_one.trans_le k1
  have t1:1≤T:=by linarith only [big,one_le_pow₀ k1 (n:=2)]
  have tp:=zero_lt_one.trans_le t1
  have kt:K≤K*T:=by simpa only [mul_one] using mul_le_mul_of_nonneg_left t1 kp.le
  let Z:=K*T+(r.val:ℝ)*K
  have kz:K≤Z:=kt.trans (le_add_of_nonneg_right (by positivity))
  let Q:Set (SL(2,ℝ)):={g|∀i j:Fin 2,g i j∈Set.Icc (-Z) Z}
  have cq:IsCompact Q:=matrix_box Z
  have pos (g:SL(2,ℝ)) (ng:f g≠0):g∈Q:=by
    have q:=scope _ _ ng
    simp only [hurwitzModularRow,Int.cast_one,Int.cast_zero,one_mul,zero_mul,add_zero,Int.cast_natCast] at q
    obtain ⟨dl,dh,ch,B,b0,bh⟩:=q
    have d:|g 1 1|≤K:=by rwa [abs_of_pos ((by positivity:0<1/K).trans_le dl)]
    have rat {w b:ℝ} (wK:|w|≤K) (bw:|(r.val:ℝ)*w+(n:ℝ)*b|≤K*T):|b|≤Z:=by
      have nn:1≤(n:ℝ):=by exact_mod_cast np
      have t:=abs_sub ((r.val:ℝ)*w+(n:ℝ)*b) ((r.val:ℝ)*w)
      rw [add_sub_cancel_left,abs_mul (n:ℝ) b,abs_mul (r.val:ℝ) w,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) r.val)] at t
      exact (le_mul_of_one_le_left (abs_nonneg _) nn).trans (t.trans (add_le_add bw (mul_le_mul_of_nonneg_left wK (Nat.cast_nonneg r.val))))
    have bh1:|g 0 1|≤Z:=by
      apply rat d
      rw [abs_mul,abs_of_pos tp] at B
      exact ((le_mul_of_one_le_left (abs_nonneg _) t1).trans B).trans kt
    have bh0:|g 0 0|≤Z:=by
      apply rat ch
      have y0:0≤(r.val:ℝ)*g 1 0+(n:ℝ)*g 0 0:=by
        simpa only [zero_mul] using (le_div_iff₀ tp).mp ((by positivity:0≤1/K).trans b0)
      rw [abs_of_nonneg y0];exact (div_le_iff₀ tp).mp bh
    intro i j;apply abs_le.mp
    fin_cases i <;> fin_cases j
    exact bh0
    exact bh1
    exact ch.trans kz
    exact d.trans kz
  have iq:IntegrableOn f Q μ:=by
    apply (integrableOn_const (C:=M) (cq.measure_lt_top (μ:=μ)).ne).mono' fm.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun _=>m _ _
  exact iq.integrable_of_forall_notMem_eq_zero (fun g h=>by by_contra ng;exact h (pos g ng))

end YoungWu
end

-- TrueHaarUnfold
section
open Matrix Real Set Finset MeasureTheory
open scoped Classical MatrixGroups
namespace YoungWu
open scoped HurwitzOrbit

theorem hurwitz_continuous_frame_coordinates:Continuous hurwitzFrameCoords:=by
  have entry (i j:Fin 2):Continuous (fun g:SL(2,ℝ)=>g i j):=
    (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)
  have n (g:SL(2,ℝ)):(g 1 0)^2+(g 1 1)^2≠0:=by
    intro f
    apply hurwitz_frame_row_nonzero g
    apply Prod.ext
    · change g 1 0=0;nlinarith only [f,sq_nonneg (g 1 1),sq_nonneg (g 1 0)]
    · change g 1 1=0;nlinarith only [f,sq_nonneg (g 1 1),sq_nonneg (g 1 0)]
  exact ((entry 1 0).prodMk (entry 1 1)).prodMk ((((entry 0 0).mul (entry 1 0)).add ((entry 0 1).mul (entry 1 1))).div (((entry 1 0).pow 2).add ((entry 1 1).pow 2)) n)

instance hurwitz_real_haar_finite_on_compacts : IsFiniteMeasureOnCompacts hurwitzRealHaar:=by
  constructor
  intro Q hQ
  have q:Function.Injective hurwitzFrameCoords:=fun x y h=> by
    simpa only [hurwitz_real_frame_coordinates] using congrArg hurwitzRealFrame h
  have B:=hQ.image hurwitz_continuous_frame_coordinates
  have v:=B.measure_lt_top (μ:=volume)
  rw [←hurwitz_frame_push_coords,Measure.map_apply hurwitz_frame_coords_measurable B.isClosed.measurableSet,
    Set.preimage_image_eq _ q] at v
  exact v

private theorem labels {α:Type*} [AddCommMonoid α] [TopologicalSpace α] [T2Space α] (n:ℕ) (f:ℕ→α):
    (∑'r:HurwitzOrbitResidues n,f r.val)=∑r∈(range n).filter (fun r:ℕ=>IsCoprime (r:ℤ) (n:ℤ)),f r:=by
  let S:Finset ℕ:=(range n).filter (fun r:ℕ=>IsCoprime (r:ℤ) (n:ℤ))
  have iff (r:ℕ):r<n ∧ n.Coprime r ↔ r∈S:=by
    simp only [S,mem_filter,Finset.mem_range,Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Nat.coprime_comm]
  let e:HurwitzOrbitResidues n ≃ S:=
    ⟨fun r=>⟨r.val,(iff _).mp r.property⟩,fun r=>⟨r.val,(iff _).mpr r.property⟩,fun _=>rfl,fun _=>rfl⟩
  exact (e.tsum_eq (fun r:S=>f r.val)).trans (Finset.tsum_subtype S f)

noncomputable def hurwitzFullUnfoldedTest (N:ℕ) (F:(ℝ×ℝ)→(ℝ×ℝ)→ℂ) (g:SL(2,ℝ)):ℂ:=
  ∑n∈Finset.Icc 1 N,∑r∈(range n).filter (fun r:ℕ=>IsCoprime (r:ℤ) (n:ℤ)),
    F (hurwitzModularRow g (1,0)) (hurwitzModularRow g (r,n))

theorem hurwitz_true_haar_unfold_compact {D:Set (SL(2,ℝ))} (fd:IsFundamentalDomain (SL(2,ℤ)) D hurwitzRealHaar)
    {T K M:ℝ} (k1:1≤K) (big:2*K^2≤T) (F:(ℝ×ℝ)→(ℝ×ℝ)→ℂ) (me:Measurable (Function.uncurry F))
    (m:∀x y,‖F x y‖≤M)
    (scope:∀x y,F x y≠0→1/K≤x.1 ∧ x.1≤K ∧ |x.2|≤K ∧ |T*y.1|≤K ∧ 1/K≤y.2/T ∧ y.2/T≤K):
    (∫g in D,∑'z:HurwitzAllPrimitiveColumns,F (hurwitzModularRow g z.val.1) (hurwitzModularRow g z.val.2) ∂hurwitzRealHaar)=
    ∫d:ℝ in Ioi 0,∫c:ℝ,d⁻¹ • (∫b:ℝ,hurwitzFullUnfoldedTest ⌈2*T*K^2⌉₊ F (hurwitzMatrixChart (c,d) b)):=by
  let N:=⌈2*T*K^2⌉₊
  let S (n:ℕ):=(range n).filter (fun r:ℕ=>IsCoprime (r:ℤ) (n:ℤ))
  let U (n r:ℕ) (g:SL(2,ℝ)):=F (hurwitzModularRow g (1,0)) (hurwitzModularRow g (r,n))
  have int (n:ℕ) (hn:n∈Finset.Icc 1 N) (r:HurwitzOrbitResidues n):Integrable (U n r.val) hurwitzRealHaar:=
    hurwitz_primitive_orbit_compact_integrable hurwitzRealHaar k1 big F me m scope (Finset.mem_Icc.mp hn).1 r
  have choose (n r:ℕ) (hr:r∈S n):r<n ∧ n.Coprime r:=by
    simpa only [S,mem_filter,Finset.mem_range,Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Nat.coprime_comm] using hr
  have Ui (n:ℕ) (hn:n∈Finset.Icc 1 N) (r:ℕ) (hr:r∈S n):Integrable (U n r) hurwitzRealHaar:=int n hn ⟨r,choose n r hr⟩
  have it:Integrable (hurwitzFullUnfoldedTest N F) hurwitzRealHaar:=
    integrable_finsetSum _ (fun n hn=>integrable_finsetSum _ (fun r hr=>Ui n hn r hr))
  have zeros (g:SL(2,ℝ)) (hg:g 1 1≤0):hurwitzFullUnfoldedTest N F g=0:=by
    apply sum_eq_zero;intro n _;apply sum_eq_zero;intro r _;by_contra z
    have lo:=(scope _ _ z).1
    simp only [hurwitzModularRow,Int.cast_one,Int.cast_zero,one_mul,zero_mul,add_zero] at lo
    exact (lt_of_lt_of_le (one_div_pos.mpr (zero_lt_one.trans_le k1)) lo).not_ge hg
  rw [←hurwitz_real_haar_integral_pos (hurwitzFullUnfoldedTest N F) it zeros,hurwitz_complete_primitive_signed_unfold hurwitzRealHaar fd k1 big F me scope int]
  change (∑n∈Finset.Icc 1 N,∑'r:HurwitzOrbitResidues n,∫g,U n r.val g ∂hurwitzRealHaar)=
    ∫g,∑n∈Finset.Icc 1 N,∑r∈S n,U n r g ∂hurwitzRealHaar
  rw [integral_finsetSum _ (fun n hn=>integrable_finsetSum _ (fun r hr=>Ui n hn r hr))]
  apply sum_congr rfl;intro n hn
  rw [integral_finsetSum _ (Ui n hn)]
  exact labels n (fun r=>∫g,U n r g ∂hurwitzRealHaar)

end YoungWu
end

-- HeckeBumpMass
section
open MeasureTheory Set Real
namespace YoungWu

noncomputable def hurwitzHeckeChartIntegral (F:ℝ→ℝ→ℝ→ℝ) : ℝ :=
  ∫ d in Ioi (0:ℝ),∫ b:ℝ,∫ c:ℝ,(6/Real.pi^2/d)*F b c d

noncomputable def hurwitzHeckeChartBump (α β η:ℝ) (f g h:ℝ→ℝ) (b c d:ℝ) : ℝ :=
  (Real.pi^2/6)/(α*β*η)*d*f (b/α)*g (c/β)*h ((d-1)/η)

private theorem bump_change {α β η:ℝ} (ap:0<α) (bp:0<β) (ep:0<η) (e1:η≤1)
    (f g h:ℝ→ℝ) (left:∀z:ℝ,z≤ -1→h z=0) (L:ℝ) :
    (∫ d in Ioi (0:ℝ),∫ b:ℝ,∫ c:ℝ,L*(f (b/α)*(g (c/β)*h ((d-1)/η)))) =
    (L*(α*β*η))*(∫x:ℝ,f x)*(∫x:ℝ,g x)*(∫x:ℝ,h x) := by
  have cv (d:ℝ) : (∫ b:ℝ,∫ c:ℝ,L*(f (b/α)*(g (c/β)*h ((d-1)/η)))) =
      ((L*(α*(∫x:ℝ,f x)))*(β*(∫x:ℝ,g x)))*h ((d-1)/η) := by
    simp_rw [integral_const_mul,integral_mul_const,Measure.integral_comp_div _ β,
      Measure.integral_comp_div _ α,abs_of_pos ap,abs_of_pos bp,smul_eq_mul]
    ring
  simp_rw [cv]
  rw [integral_const_mul]
  have away : ∀ d:ℝ,d∉Ioi (0:ℝ) → h ((d-1)/η)=0 := by
    intro d bad
    apply left
    apply (div_le_iff₀ ep).mpr
    have q : d≤0 := le_of_not_gt bad
    linarith
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero away]
  have shift : (∫ x:ℝ,h ((x-1)/η))=∫ x:ℝ,h (x/η) := by
    exact integral_add_right_eq_self (fun u:ℝ=>h (u/η)) (-1)
  rw [shift,Measure.integral_comp_div,abs_of_pos ep,smul_eq_mul]
  ring

theorem hurwitz_hecke_bump_mass {α β η:ℝ} (ap:0<α) (bp:0<β) (ep:0<η) (e1:η≤1)
    (f g h:ℝ→ℝ) (left:∀ z:ℝ,z≤ -1→h z=0) :
    hurwitzHeckeChartIntegral (hurwitzHeckeChartBump α β η f g h) =
      (∫ x:ℝ,f x)*(∫ x:ℝ,g x)*(∫ x:ℝ,h x) := by
  let L := 1/(α*β*η)
  have eqn (d:ℝ) (dp:d∈Ioi (0:ℝ)) (b c:ℝ) :
      (6/Real.pi^2/d)*hurwitzHeckeChartBump α β η f g h b c d =
      L*(f (b/α)*(g (c/β)*h ((d-1)/η))) := by
    dsimp only [L,hurwitzHeckeChartBump]
    field_simp [Real.pi_ne_zero,ne_of_gt (show 0<d from dp),ap.ne',bp.ne',ep.ne']
  unfold hurwitzHeckeChartIntegral
  calc
    _ = ∫ d in Ioi (0:ℝ),∫ b:ℝ,∫ c:ℝ,L*(f (b/α)*(g (c/β)*h ((d-1)/η))) :=
      setIntegral_congr_fun measurableSet_Ioi (fun d hd=>by simp_rw [eqn d hd])
    _ = _ := by
      rw [bump_change ap bp ep e1 f g h left L]
      dsimp only [L]
      rw [one_div,inv_mul_cancel₀ (by positivity),one_mul]

theorem hurwitz_hecke_bump_square {α β η:ℝ} (ap:0<α) (bp:0<β) (ep:0<η) (e1:η≤1)
    (f g h:ℝ→ℝ) (left:∀ z:ℝ,z≤ -1→h z=0) :
    hurwitzHeckeChartIntegral (fun b c d=>(hurwitzHeckeChartBump α β η f g h b c d)^2) =
    (Real.pi^2/6)/(α*β*η)*(∫ x:ℝ,(f x)^2)*(∫ x:ℝ,(g x)^2)*
      (∫ x:ℝ,(1+η*x)*(h x)^2) := by
  let L := (Real.pi^2/6)/(α*β*η)^2
  let h₂ := fun x:ℝ=>(1+η*x)*(h x)^2
  have h₂left (x:ℝ) (hx:x≤ -1): h₂ x=0 := by simp [h₂,left x hx]
  have eqn (d:ℝ) (dp:d∈Ioi (0:ℝ)) (b c:ℝ) :
      (6/Real.pi^2/d)*(hurwitzHeckeChartBump α β η f g h b c d)^2 =
      L*((f (b/α))^2*((g (c/β))^2*h₂ ((d-1)/η))) := by
    dsimp only [L,h₂,hurwitzHeckeChartBump]
    field_simp [Real.pi_ne_zero,ne_of_gt (show 0<d from dp),ap.ne',bp.ne',ep.ne']
    ring
  unfold hurwitzHeckeChartIntegral
  calc
    _ = ∫ d in Ioi (0:ℝ),∫ b:ℝ,∫ c:ℝ,L*((f (b/α))^2*((g (c/β))^2*h₂ ((d-1)/η))) :=
      setIntegral_congr_fun measurableSet_Ioi (fun d hd=>by simp_rw [eqn d hd])
    _ = _ := by
      rw [bump_change ap bp ep e1 (fun x=>(f x)^2) (fun x=>(g x)^2) h₂ h₂left L]
      dsimp only [L,h₂]
      field_simp [ap.ne',bp.ne',ep.ne']

end YoungWu
end

-- HeckePhysicalUnfold
section
open MeasureTheory
open scoped ENNReal
namespace YoungWu

open scoped HurwitzOrbit

noncomputable def hurwitzSLPeriod (f:HurwitzRealSL→ℝ≥0∞):HurwitzRealSL→ℝ≥0∞:=
  hurwitzHeckePeriod (Γ:=HurwitzIntSL) f

noncomputable def hurwitzSLDetPacket {N q:ℕ} (hN:0<N) (f:HurwitzRealSL→ℝ≥0∞):HurwitzRealSL→ℝ≥0∞:=
  hurwitzHeckePacketOp (hurwitzHeckeUnitMatrix (q:=q) hN) f

section integration
local instance : Countable HurwitzIntMatrix:=inferInstanceAs (Countable (Fin 2→Fin 2→ℤ))
local instance : Countable HurwitzIntSL:=Subtype.val_injective.countable

private instance measurableGamma:MeasurableConstSMul HurwitzIntSL HurwitzRealSL:=
  ⟨fun γ=>measurable_const_mul (hurwitzHeckeRealEmbedding γ)⟩

private instance invariantGamma (μ:Measure HurwitzRealSL) [μ.IsMulLeftInvariant]:
    SMulInvariantMeasure HurwitzIntSL HurwitzRealSL μ:=
  ⟨fun γ _ hs=>(measurePreserving_mul_left μ (hurwitzHeckeRealEmbedding γ)).measure_preimage hs.nullMeasurableSet⟩

theorem hurwitz_sl_packet_unfold {N q:ℕ} (hN:0<N) {μ:Measure HurwitzRealSL} [μ.IsMulLeftInvariant]
    {s:Set HurwitzRealSL} (fd:IsFundamentalDomain HurwitzIntSL s μ)
    {f g:HurwitzRealSL→ℝ≥0∞} (fm:Measurable f) (gm:Measurable g):
    (∫⁻x in s,hurwitzSLPeriod g x*hurwitzSLDetPacket (q:=q) hN f x ∂μ)=
      ∑'A:HurwitzHeckeIntegralLayer N q,∫⁻x,f (hurwitzHeckeUnitMatrix hN A*x)*g x ∂μ := by
  apply hurwitz_hecke_packet_unfold fd _ (fun γ=>hurwitzHeckeLayerRightEquiv γ) (fun γ A x=>?_) fm gm
  change _*(hurwitzHeckeRealEmbedding γ*x)=_*x
  rw [hurwitz_hecke_layer_right,mul_assoc]

theorem hurwitz_sl_packet_selfadjoint {N q:ℕ} (hN:0<N) {μ:Measure HurwitzRealSL} [μ.IsMulLeftInvariant]
    {s:Set HurwitzRealSL} (fd:IsFundamentalDomain HurwitzIntSL s μ)
    {f g:HurwitzRealSL→ℝ≥0∞} (fm:Measurable f) (gm:Measurable g):
    (∫⁻x in s,hurwitzSLPeriod g x*hurwitzSLDetPacket (q:=q) hN f x ∂μ)=
      ∫⁻x in s,hurwitzSLPeriod f x*hurwitzSLDetPacket (q:=q) hN g x ∂μ := by
  rw [hurwitz_sl_packet_unfold hN fd fm gm,hurwitz_sl_packet_unfold hN fd gm fm]
  exact hurwitz_hecke_packet_pair_symmetry μ _ (hurwitzHeckeLayerAdjEquiv N q)
    (hurwitz_hecke_layer_inverse hN) f g

end integration
end YoungWu
end

-- HeckeUnitProduct
section
open Matrix Real
open scoped ENNReal Classical
namespace YoungWu

def hurwitzHeckeDegreeOne:HurwitzIntSL ≃ HurwitzDetFull 1 where
  toFun γ:=⟨γ.val,by simp,Or.inl rfl⟩
  invFun A:=⟨A.val,by simpa using A.2.1⟩
  left_inv:=fun _=>rfl
  right_inv:=fun _=>rfl

def hurwitzHeckeFiniteRep {p:ℕ} (i:HurwitzHeckeLine p):HurwitzDetFull p:=
  ⟨hurwitzHeckeBasisMatrix i,hurwitz_hecke_basis_matrix_det i,Or.inl rfl⟩

def hurwitzHeckeIntegralMul {n k m:ℕ} (prod:n*k=m) (A:HurwitzDetFull n) (B:HurwitzDetFull k):HurwitzDetFull m:=
  ⟨A.val*B.val,by rw [Matrix.det_mul,A.2.1,B.2.1,←Nat.cast_mul,prod],Or.inl rfl⟩

theorem hurwitz_hecke_unit_mul {n k m:ℕ} (prod:n*k=m) (np:0<n) (kp:0<k) (mp:0 < m) (A:HurwitzDetFull n) (B:HurwitzDetFull k):
    hurwitzHeckeUnitMatrix mp (hurwitzHeckeIntegralMul prod A B)=hurwitzHeckeUnitMatrix np A*hurwitzHeckeUnitMatrix kp B:=by
  apply Subtype.ext
  let f:HurwitzIntMatrix→+*Matrix (Fin 2) (Fin 2) ℝ:=(Int.castRingHom ℝ).mapMatrix
  change (sqrt (m:ℝ))⁻¹ • f (A.val*B.val)=((sqrt (n:ℝ))⁻¹ • f A.val)*((sqrt (k:ℝ))⁻¹ • f B.val)
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,map_mul,←prod,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg n),mul_inv]

theorem hurwitz_hecke_unit_one (γ:HurwitzIntSL):
    hurwitzHeckeUnitMatrix (by decide:0<1) (hurwitzHeckeDegreeOne γ)=hurwitzHeckeRealEmbedding γ:=by
  apply Subtype.ext;change (sqrt (1:ℕ))⁻¹ • (Int.castRingHom ℝ).mapMatrix γ.val=_
  simp only [Nat.cast_one,sqrt_one,inv_one,one_smul];rfl

noncomputable def hurwitzFiniteStepTest (p:ℕ) [Fact p.Prime] (f:HurwitzRealSL→ℝ≥0∞) (x:HurwitzRealSL):ℝ≥0∞:=
  ∑i:HurwitzHeckeLine p,f (hurwitzHeckeUnitMatrix (Fact.out:p.Prime).pos (hurwitzHeckeFiniteRep i)*x)

noncomputable def hurwitzHeckeRawTest {n:ℕ} (np:0<n) (f:HurwitzRealSL→ℝ≥0∞) (x:HurwitzRealSL) (A:HurwitzIntMatrix):ℝ≥0∞:=
  if h:A.det=n then f (hurwitzHeckeUnitMatrix np (⟨A,h,Or.inl rfl⟩:HurwitzDetFull n)*x) else 0

theorem hurwitz_hecke_raw_test {n q:ℕ} (np:0<n) (f:HurwitzRealSL→ℝ≥0∞) (x:HurwitzRealSL) (A:HurwitzHeckeIntegralLayer n q):
    hurwitzHeckeRawTest np f x A.val=f (hurwitzHeckeUnitMatrix np A*x):=by
  rw [hurwitzHeckeRawTest,dite_eq_left A.2.1];rfl

theorem hurwitz_hecke_step_period (p:ℕ) [Fact p.Prime] (f:HurwitzRealSL→ℝ≥0∞) (x:HurwitzRealSL):
    hurwitzSLPeriod (hurwitzFiniteStepTest p f) x=hurwitzSLDetPacket (q:=0) (Fact.out:p.Prime).pos f x:=by
  let pp:0<p:=(Fact.out:p.Prime).pos
  let A (i:HurwitzHeckeLine p):=hurwitzHeckeFiniteRep i
  let w:=hurwitzHeckeRawTest pp f x
  have e:=hurwitz_hecke_layer_fiber_sum (show p*1=p from mul_one _) w
  simp_rw [hurwitz_hecke_prime_line_count,one_smul] at e
  let g (γ:HurwitzIntSL) (i:HurwitzHeckeLine p):=f (hurwitzHeckeUnitMatrix pp (A i)*(hurwitzHeckeRealEmbedding γ*x))
  change (∑'γ:HurwitzIntSL,∑i:HurwitzHeckeLine p,g γ i)=_
  calc
    _ = ∑'γ:HurwitzIntSL,∑'i:HurwitzHeckeLine p,g γ i:=tsum_congr (fun γ=>(tsum_fintype _).symm)
    _ = ∑'i:HurwitzHeckeLine p,∑'γ:HurwitzIntSL,g γ i:=tsum_comm
    _ = ∑'i:HurwitzHeckeLine p,∑'U:HurwitzDetFull 1,w (hurwitzHeckeBasisMatrix i*U.val) := by
      apply tsum_congr;intro i
      rw [←hurwitzHeckeDegreeOne.tsum_eq (fun U=>w (hurwitzHeckeBasisMatrix i*U.val))]
      apply tsum_congr;intro γ
      let B:=hurwitzHeckeIntegralMul (show p*1=p from mul_one _) (A i) (hurwitzHeckeDegreeOne γ)
      change f (_*(_*x))=hurwitzHeckeRawTest pp f x B.val
      rw [hurwitz_hecke_raw_test,show hurwitzHeckeUnitMatrix pp B=
        hurwitzHeckeUnitMatrix pp (A i)*hurwitzHeckeUnitMatrix (by decide:0<1) (hurwitzHeckeDegreeOne γ) from hurwitz_hecke_unit_mul ..,
        hurwitz_hecke_unit_one,mul_assoc]
    _ = _ := e.trans (tsum_congr (fun U=>hurwitz_hecke_raw_test pp f x U))

end YoungWu
end

-- HaarPhysicalChart
section
open Matrix Real MeasureTheory Set Finset
open scoped Classical MatrixGroups
namespace YoungWu
open scoped HurwitzOrbit

noncomputable def hurwitzOppositeRayKernel (T a b:ℝ) (S:Set ℝ) (ω:ℝ→ℝ→ℂ) (s:Bool)
    (x y:ℝ×ℝ):ℂ:=
  ω x.1 x.2*(S.indicator (fun v=>if y.2/T∈Set.Ioc a b then hurwitzNormalizedSignedProfile s (v*(y.2/T)) else 0) (T*y.1))

theorem hurwitz_opposite_kernel_measurable (T a b:ℝ) {S:Set ℝ} (sm:MeasurableSet S) {ω:ℝ→ℝ→ℂ}
    (om:Measurable (Function.uncurry ω)) (s:Bool):Measurable (Function.uncurry (hurwitzOppositeRayKernel T a b S ω s)):=by
  let v:=fun z:(ℝ×ℝ)×(ℝ×ℝ)=>T*z.2.1
  let w:=fun z:(ℝ×ℝ)×(ℝ×ℝ)=>z.2.2/T
  have vm:Measurable v:=measurable_snd.fst.const_mul _
  have wm:Measurable w:=measurable_snd.snd.div_const _
  have fm:Measurable (fun z:(ℝ×ℝ)×(ℝ×ℝ)=>if w z∈Set.Ioc a b then hurwitzNormalizedSignedProfile s (v z*w z) else 0):=
    Measurable.ite (measurableSet_Ioc.preimage wm) ((hurwitz_signed_profile_measurable s).comp (vm.mul wm)) measurable_const
  have m:= (om.comp measurable_fst).mul (fm.indicator (sm.preimage vm))
  convert m using 1
  funext z;by_cases h:v z∈S <;> simp [Function.uncurry,hurwitzOppositeRayKernel,Set.indicator,v,w] at h ⊢

theorem hurwitz_opposite_kernel_matrix {T K d c a b:ℝ} (k1:1≤K) (tp:0<T) (dp:0<d) (al:1/K≤a)
    (S:Set ℝ) (sm:MeasurableSet S) (sub:S⊆Set.Icc (1/K) K) (ω:ℝ→ℝ→ℂ) (s:Bool) (N:ℕ):
    ((6/π^2:ℝ):ℂ)*(d⁻¹ • (∫z:ℝ,hurwitzFullUnfoldedTest N (hurwitzOppositeRayKernel T a b S ω s) (hurwitzMatrixChart (c,d) z)))=
      ω d c*hurwitzHaarRadialOrbitSum N T c d a b dp S s:=by
  let E:=hurwitzNormalizedSignedProfile s
  let D:=fun (v w:ℝ)=>S.indicator (fun z=>if w∈Set.Ioc a b then E (z*w) else 0) v
  let U (n r:ℕ) (z:ℝ):=let q:=hurwitzOrbitRow T n r (hurwitzHaarRowChart z c d dp.ne');D q.1 q.2
  let J (n:ℕ):=(range n).filter (fun r:ℕ=>IsCoprime (r:ℤ) (n:ℤ))
  have kp:=zero_lt_one.trans_le k1
  have pp:0<1/K:=by positivity
  obtain ⟨Z,_,H⟩:=hurwitz_signed_profile_lipschitz (mul_pos pp pp)
  have ui (n:ℕ) (hn:n∈Finset.Icc 1 N) (r:ℕ):Integrable (U n r):=by
    have np:0<(n:ℝ):=Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    let z1:=fun z:ℝ=>T*((n:ℝ)*z+(r:ℝ)*d)
    let z2:=fun z:ℝ=>((n:ℝ)*((1+z*c)/d)+(r:ℝ)*c)/T
    have zm:Measurable z1:=by dsimp only [z1];fun_prop
    have wm:Measurable z2:=by dsimp only [z2];fun_prop
    let A:=fun z:ℝ=>if z2 z∈Set.Ioc a b then E (z1 z*z2 z) else 0
    have am:Measurable A:=Measurable.ite (measurableSet_Ioc.preimage wm)
      ((hurwitz_signed_profile_measurable s).comp (zm.mul wm)) measurable_const
    have e (z:ℝ):U n r z=(z1 ⁻¹' S).indicator A z:=by
      change S.indicator (fun v=>if z2 z∈Set.Ioc a b then E (v*z2 z) else 0) (z1 z)=_
      by_cases h:z1 z∈S
      · rw [Set.indicator_of_mem h,Set.indicator_of_mem (show z∈z1 ⁻¹' S from h)]
      · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (show z∉z1 ⁻¹' S from h)]
    have um:Measurable (U n r):= (funext e).symm ▸ am.indicator (sm.preimage zm)
    let V:=(K+|T*(r:ℝ)*d|)/(T*(n:ℝ))
    have hit {z:ℝ} (h:U n r z≠0):z1 z∈S ∧ z2 z∈Set.Ioc a b:=by
      by_cases hz:z1 z∈S
      · refine ⟨hz,?_⟩;by_contra q;exact h (by rw [e,Set.indicator_of_mem (show z∈z1 ⁻¹' S from hz)];simp only [A,ite_eq_right q])
      · exact False.elim (h (by rw [e,Set.indicator_of_notMem (show z∉z1 ⁻¹' S from hz)]))
    have box {z:ℝ} (h:U n r z≠0):z∈Set.Icc (-V) V:=by
      apply abs_le.mp;apply (le_div_iff₀ (mul_pos tp np)).mpr
      have v:=sub (hit h).1
      have q:|z1 z|≤K:=by rw [abs_of_pos (pp.trans_le v.1)];exact v.2
      have y:z1 z-T*(r:ℝ)*d=z*(T*(n:ℝ)):=by dsimp only [z1];ring
      exact (show |z| *(T*(n:ℝ))=|z1 z-T*(r:ℝ)*d| by rw [y,abs_mul,abs_of_pos (mul_pos tp np)]).le.trans
        ((abs_sub ..).trans (add_le_add q le_rfl))
    have iq:IntegrableOn (U n r) (Set.Icc (-V) V):=by
      apply (integrableOn_const (C:=Z) measure_Icc_lt_top.ne).mono' um.aestronglyMeasurable
      apply Filter.Eventually.of_forall;intro z
      by_cases hz:U n r z=0
      · rw [hz,norm_zero];exact (norm_nonneg _).trans ((H s).1 (1/K*(1/K)) le_rfl)
      obtain ⟨v,w⟩:=hit hz
      rw [e,Set.indicator_of_mem (show z∈z1 ⁻¹' S from v)];dsimp only [A];rw [ite_eq_left w]
      exact (H s).1 _ (mul_le_mul (sub v).1 (al.trans w.1.le) pp.le (pp.trans_le (sub v).1).le)
    exact iq.integrable_of_forall_notMem_eq_zero (fun z h=>Classical.byContradiction (fun hz=>h (box hz)))
  have eq (z:ℝ):hurwitzFullUnfoldedTest N (hurwitzOppositeRayKernel T a b S ω s) (hurwitzMatrixChart (c,d) z)=
      ∑n∈Finset.Icc 1 N,∑r∈J n,ω d c*U n r z:=by
    rw [hurwitz_matrix_chart_basic z c d dp.ne'];apply sum_congr rfl;intro n _;apply sum_congr rfl;intro r _
    change ω (1*d+0*z) (1*c+0*((1+z*c)/d))*D (T*((r:ℝ)*d+(n:ℝ)*z)) (((r:ℝ)*c+(n:ℝ)*((1+z*c)/d))/T)=
      ω d c*D (T*((n:ℝ)*z+(r:ℝ)*d)) (((n:ℝ)*((1+z*c)/d)+(r:ℝ)*c)/T)
    simp only [one_mul,zero_mul,add_zero];rw [add_comm ((r:ℝ)*d),add_comm ((r:ℝ)*c)]
  simp_rw [eq]
  rw [integral_finsetSum _ (fun n hn=>integrable_finsetSum _ (fun r _=>(ui n hn r).const_mul (ω d c)))]
  unfold hurwitzHaarRadialOrbitSum
  simp only [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_div]
  rw [←mul_assoc,Finset.mul_sum]
  conv_rhs => rw [Finset.mul_sum]
  apply sum_congr rfl;intro n hn
  rw [integral_finsetSum _ (fun r _=>(ui n hn r).const_mul (ω d c)),Finset.mul_sum]
  conv_rhs => rw [←mul_assoc,Finset.mul_sum]
  apply sum_congr rfl;intro r _
  rw [MeasureTheory.integral_const_mul];dsimp only [U,D,E];push_cast;ring

end YoungWu
end
