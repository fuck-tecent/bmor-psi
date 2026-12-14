import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part037HeckeRealBump
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part038IndependentProfileProduct
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part028RadialFarVariation
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part035HaarAspectWindow
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part030RadialMellinPair
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part034PhysicalOppositeSector

-- HeckeSmoothRadial
section
open Real Set MeasureTheory
open scoped Classical MatrixGroups YoungWu.HurwitzOrbit
namespace YoungWu

noncomputable def hurwitzSmoothSignedRow (s:Bool) (χ:(ℝ×ℝ)→ℂ) (x:ℝ×ℝ):ℂ:=
  χ x*hurwitzNormalizedSignedProfile s (x.1*|x.2|)

private theorem box_profile_of_lipschitz {q Z:ℝ} (z0:0≤Z)
    (P:∀s:Bool,(∀x:ℝ,q/2≤x→‖hurwitzNormalizedSignedProfile s x‖≤Z) ∧
      ∀{x y:ℝ},q/2≤x→q/2≤y→‖hurwitzNormalizedSignedProfile s x-hurwitzNormalizedSignedProfile s y‖≤Z*|x-y|):
    ∀{A B L:ℝ},0<A→0<B→0≤L→q≤A*B→∀χ:(ℝ×ℝ)→ℂ,Measurable χ→
    (∀x,‖χ x‖≤1)→(∀x,χ x≠0→A≤x.1 ∧ x.1≤2*A ∧ B/2≤|x.2| ∧ |x.2|≤B)→
    (∀x y,‖χ x-χ y‖≤L*(|x.1-y.1|/A+|x.2-y.2|/B))→∀s:Bool,
    ∃R:HurwitzSmoothRowBox (hurwitzSmoothSignedRow s χ),R.A=A ∧ R.B=B ∧ R.M=Z ∧ R.L=Z*(L+2*A*B):=by
  intro A B L ap bp l0 area χ cm cap scope lip s
  let t:=fun x:ℝ×ℝ=>x.1*|x.2|
  let F:=fun x:ℝ×ℝ=>hurwitzNormalizedSignedProfile s (t x)
  let W:=hurwitzSmoothSignedRow s χ
  let dist:=fun (x y:ℝ×ℝ)=>|x.1-y.1|/A+|x.2-y.2|/B
  have tm:Measurable t:=measurable_fst.mul measurable_snd.abs
  have wm:Measurable W:=cm.mul ((hurwitz_signed_profile_measurable s).comp tm)
  have lo (x:ℝ×ℝ) (h:χ x≠0):q/2≤t x:=by
    have u:=scope x h
    dsimp only [t];nlinarith only [mul_le_mul u.1 u.2.2.1 (by positivity:0≤B/2) (ap.trans_le u.1).le,area]
  have bounds (x) (h:χ x≠0):‖F x‖≤Z:=(P s).1 _ (lo x h)
  have wn (x):‖W x‖≤Z:=by
    change ‖χ x*F x‖≤_
    by_cases c:χ x=0
    · rwa [c,zero_mul,norm_zero]
    rw [norm_mul];exact (mul_le_mul (cap x) (bounds x c) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have ws (x:ℝ×ℝ) (h:W x≠0):A≤x.1 ∧ x.1≤2*A ∧ |x.2|≤B:=by
    have c:(χ x)≠0:=left_ne_zero_of_mul h
    exact ⟨(scope x c).1,(scope x c).2.1,(scope x c).2.2.2⟩
  have td (x y:ℝ×ℝ) (cx:χ x≠0) (cy:χ y≠0):
      |t x-t y|≤(2*A*B)*dist x y:=by
    have sx:=scope x cx
    have sy:=scope y cy
    have e:t x-t y=(x.1-y.1)*|x.2|+y.1*(|x.2|-|y.2|):=by dsimp [t];ring
    rw [e];apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_abs,abs_of_pos (ap.trans_le sy.1)]
    have m1:=mul_le_mul_of_nonneg_left sx.2.2.2 (abs_nonneg (x.1-y.1))
    have m2:=mul_le_mul sy.2.1 (abs_abs_sub_abs_le_abs_sub x.2 y.2) (abs_nonneg (|x.2|-|y.2|)) (by positivity:0≤2*A)
    have eq:(2*A*B)*dist x y=2*B*|x.1-y.1|+2*A*|x.2-y.2|:=by
      dsimp only [dist];field_simp
    rw [eq]
    nlinarith only [m1,m2,mul_nonneg bp.le (abs_nonneg (x.1-y.1))]
  have err (x y:ℝ×ℝ):‖W x-W y‖≤Z*(L+2*A*B)*dist x y:=by
    have dn:0≤dist x y:=by dsimp [dist];positivity
    have lc:=lip x y
    change ‖χ x-χ y‖≤L*dist x y at lc
    have base:Z*(L*dist x y)≤Z*(L+2*A*B)*dist x y:=by nlinarith only [mul_nonneg (mul_nonneg z0 (mul_nonneg ap.le bp.le)) dn]
    by_cases cx:χ x=0
    · change ‖χ x*F x-χ y*F y‖≤_;rw [cx,zero_mul,zero_sub,norm_neg,norm_mul]
      by_cases cy:χ y=0
      · rw [cy,norm_zero,zero_mul];positivity
      rw [cx,zero_sub,norm_neg] at lc
      exact (mul_le_mul lc (bounds y cy) (norm_nonneg _) (mul_nonneg l0 dn)).trans ((mul_comm _ Z).le.trans base)
    by_cases cy:χ y=0
    · change ‖χ x*F x-χ y*F y‖≤_;rw [cy,zero_mul,sub_zero,norm_mul]
      rw [cy,sub_zero] at lc
      exact (mul_le_mul lc (bounds x cx) (norm_nonneg _) (mul_nonneg l0 dn)).trans ((mul_comm _ Z).le.trans base)
    have e:W x-W y=(χ x-χ y)*F x+χ y*(F x-F y):=by dsimp only [W,hurwitzSmoothSignedRow,F,t];ring
    rw [e];apply (norm_add_le ..).trans;rw [norm_mul,norm_mul]
    have m1:=mul_le_mul lc (bounds x cx) (norm_nonneg _) (mul_nonneg l0 dn)
    have m2:‖F x-F y‖≤Z*((2*A*B)*dist x y):=((P s).2 (lo x cx) (lo y cy)).trans (mul_le_mul_of_nonneg_left (td x y cx cy) z0)
    have m3:=mul_le_mul (cap y) m2 (norm_nonneg _) zero_le_one
    nlinarith only [m1,m3]
  exact ⟨⟨A,B,Z,Z*(L+2*A*B),ap,bp,z0,by positivity,wm,wn,ws,err⟩,rfl,rfl,rfl,rfl⟩

theorem hurwitz_signed_profile_polynomial :
    ∃Z:ℝ,0≤Z ∧ ∀{K:ℝ},1≤K→∀s:Bool,(∀x:ℝ,1/K≤x→‖hurwitzNormalizedSignedProfile s x‖≤Z*K^2) ∧
    ∀{x y:ℝ},1/K≤x→1/K≤y→‖hurwitzNormalizedSignedProfile s x-hurwitzNormalizedSignedProfile s y‖≤Z*K^2*|x-y|:=by
  obtain ⟨Z,z0,F⟩:=hurwitz_signed_profile_derivative (σ:=3/4) (by norm_num) (by norm_num)
  refine ⟨Z,z0,?_⟩
  intro K k1 s
  have kp:0<K:=zero_lt_one.trans_le k1
  have ip:0<1/K:=one_div_pos.mpr kp
  have i1:1/K≤1:=(div_le_one kp).mpr k1
  have envelope {x:ℝ} (hx:1/K≤x):Z*x^(-(3/4):ℝ)≤Z*K:=by
    apply mul_le_mul_of_nonneg_left _ z0
    apply (rpow_le_rpow_of_nonpos ip hx (by norm_num: (-(3/4):ℝ)≤0)).trans
    apply (rpow_le_rpow_of_exponent_ge ip i1 (show (-1:ℝ)≤-(3/4) by norm_num)).trans
    rw [Real.rpow_neg_one,one_div,inv_inv]
  constructor
  · intro x hx
    apply ((F s (ip.trans_le hx)).2.1.trans (envelope hx)).trans
    nlinarith only [mul_nonneg (mul_nonneg z0 kp.le) (sub_nonneg.mpr k1)]
  · intro x y hx hy
    have t:=(convex_Ici (1/K)).norm_image_sub_le_of_norm_deriv_le
      (f:=hurwitzNormalizedSignedProfile s) (𝕜:=ℝ) (C:=Z*K^2)
      (fun w hw=>(F s (ip.trans_le hw)).1)
      (fun w hw=>by
        have q:=((F s (ip.trans_le hw)).2.2).trans (envelope hw)
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (ip.trans_le hw)] at q
        have a:1/K*‖deriv (hurwitzNormalizedSignedProfile s) w‖≤Z*K:=(mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans q
        have b:=mul_le_mul_of_nonneg_left a kp.le
        rwa [←mul_assoc,one_div,mul_inv_cancel₀ kp.ne',one_mul,show K*(Z*K)=Z*K^2 by ring] at b)
      (show y∈Ici (1/K) from hy) (show x∈Ici (1/K) from hx)
    simpa only [Real.norm_eq_abs] using t

theorem hurwitz_signed_box_polynomial :
    ∃Z:ℝ,0≤Z ∧ ∀{K A B L:ℝ},1≤K→0<A→0<B→0≤L→2/K≤A*B→∀χ:(ℝ×ℝ)→ℂ,Measurable χ→
    (∀x,‖χ x‖≤1)→(∀x,χ x≠0→A≤x.1 ∧ x.1≤2*A ∧ B/2≤|x.2| ∧ |x.2|≤B)→
    (∀x y,‖χ x-χ y‖≤L*(|x.1-y.1|/A+|x.2-y.2|/B))→∀s:Bool,
    ∃R:HurwitzSmoothRowBox (hurwitzSmoothSignedRow s χ),R.A=A ∧ R.B=B ∧ R.M=Z*K^2 ∧ R.L=(Z*K^2)*(L+2*A*B):=by
  obtain ⟨Z,z0,P⟩:=hurwitz_signed_profile_polynomial
  refine ⟨Z,z0,?_⟩
  intro K A B L k1 ap bp l0 area
  have id:(2/K)/2=1/K:=by ring
  apply box_profile_of_lipschitz (q:=2/K) (by positivity) _ ap bp l0 area
  simpa only [id] using P k1

end YoungWu
end

-- HeckeBoxTaper
section
open Real MeasureTheory Set
open scoped Classical
namespace YoungWu

noncomputable def hurwitzBoxTaper (l u ε x:ℝ):ℝ:=max 0 (min 1 (min ((x-l)/ε) ((u-x)/ε)))

private theorem taper_bd (l u ε x:ℝ):0≤hurwitzBoxTaper l u ε x ∧ hurwitzBoxTaper l u ε x≤1:=
  ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩

private theorem taper_pos {l u ε x:ℝ} (ep:0<ε) (nz:hurwitzBoxTaper l u ε x≠0):l<x ∧ x<u:=by
  have pos:0<hurwitzBoxTaper l u ε x:=lt_of_le_of_ne (taper_bd ..).1 (Ne.symm nz)
  have a:=lt_min_iff.mp ((lt_max_iff.mp pos).resolve_left (lt_irrefl _))
  exact ⟨sub_pos.mp ((div_pos_iff_of_pos_right ep).mp (lt_min_iff.mp a.2).1),sub_pos.mp ((div_pos_iff_of_pos_right ep).mp (lt_min_iff.mp a.2).2)⟩

theorem hurwitz_taper_interior {l u ε x:ℝ} (ep:0<ε) (low:l+ε≤x) (high:x≤u-ε):hurwitzBoxTaper l u ε x=1:=by
  have a:1≤(x-l)/ε:=(le_div_iff₀ ep).mpr (by linarith)
  have b:1≤(u-x)/ε:=(le_div_iff₀ ep).mpr (by linarith)
  exact (taper_bd ..).2.antisymm ((le_min le_rfl (le_min a b)).trans (le_max_right ..))

theorem hurwitz_taper_lipschitz {ε:ℝ} (ep:0<ε) (l u x y:ℝ):
    |hurwitzBoxTaper l u ε x-hurwitzBoxTaper l u ε y|≤|x-y|/ε:=by
  have a:|(x-l)/ε-(y-l)/ε|=|x-y|/ε:=by rw [←sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos ep]
  have b:|(u-x)/ε-(u-y)/ε|=|x-y|/ε:=by rw [←sub_div,sub_sub_sub_cancel_left,abs_div,abs_sub_comm y x,abs_of_pos ep]
  apply (abs_max_sub_max_le_max ..).trans;apply max_le
  · simp only [sub_self,abs_zero];positivity
  · apply (abs_min_sub_min_le_max ..).trans;apply max_le
    · simp only [sub_self,abs_zero];positivity
    · exact (abs_min_sub_min_le_max ..).trans (max_le a.le b.le)

noncomputable def hurwitzBoxCutoff (neg:Bool) (A B ε l u j t:ℝ) (x:ℝ×ℝ):ℂ:=
  ((hurwitzBoxTaper l u ε (x.1/A)*hurwitzBoxTaper j t ε ((if neg then -x.2 else x.2)/B):ℝ):ℂ)

theorem hurwitz_box_cutoff_data {A B ε l u j t:ℝ} (ap:0<A) (bp:0<B) (ep:0<ε)
    (ll:1≤l) (uh:u≤2) (jl:1/2≤j) (th:t≤1) (neg:Bool):
    let χ:=hurwitzBoxCutoff neg A B ε l u j t
    Measurable χ ∧ (∀x,‖χ x‖≤1) ∧ (∀x,χ x≠0→A≤x.1 ∧ x.1≤2*A ∧ B/2≤|x.2| ∧ |x.2|≤B) ∧
    (∀x y,‖χ x-χ y‖≤ε⁻¹*(|x.1-y.1|/A+|x.2-y.2|/B)) ∧
    ∀x,l+ε≤x.1/A → x.1/A≤u-ε → j+ε≤(if neg then -x.2 else x.2)/B → (if neg then -x.2 else x.2)/B≤t-ε → χ x=1:=by
  intro χ
  let v:=fun x:ℝ×ℝ=>if neg then -x.2 else x.2
  let a:=fun x:ℝ×ℝ=>hurwitzBoxTaper l u ε (x.1/A)
  let b:=fun x:ℝ×ℝ=>hurwitzBoxTaper j t ε (v x/B)
  have mag (x):|v x|=|x.2|:=by cases neg <;>simp [v]
  have diff (x y):|v x-v y|=|x.2-y.2|:=by
    cases neg
    · rfl
    · change |(-x.2)-(-y.2)|=|x.2-y.2|;rw [neg_sub_neg,abs_sub_comm]
  refine ⟨?_,?_,?_,?_,?_⟩
  · change Measurable (fun x:ℝ×ℝ=>((hurwitzBoxTaper l u ε (x.1/A)*hurwitzBoxTaper j t ε ((if neg then -x.2 else x.2)/B):ℝ):ℂ))
    cases neg <;> dsimp only [hurwitzBoxTaper,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  · intro x;change ‖((a x*b x:ℝ):ℂ)‖≤1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (taper_bd ..).1 (taper_bd ..).1)]
    exact (mul_le_mul (taper_bd ..).2 (taper_bd ..).2 (taper_bd ..).1 zero_le_one).trans_eq (one_mul _)
  · intro x h
    change ((a x*b x:ℝ):ℂ)≠0 at h
    obtain ⟨nx,ny⟩:=mul_ne_zero_iff.mp (Complex.ofReal_ne_zero.mp h)
    obtain ⟨xl,xu⟩:=taper_pos ep nx;obtain ⟨yl,yu⟩:=taper_pos ep ny
    have xl':A≤x.1:=by simpa only [one_mul] using (le_div_iff₀ ap).mp (ll.trans xl.le)
    have vp:0<v x:=(div_pos_iff_of_pos_right bp).mp (lt_trans (by linarith only [jl]) yl)
    rw [←mag,abs_of_pos vp]
    refine ⟨xl',(div_le_iff₀ ap).mp (xu.le.trans uh),?_,?_⟩
    · linarith only [(le_div_iff₀ bp).mp (jl.trans yl.le)]
    · simpa only [one_mul] using (div_le_iff₀ bp).mp (yu.le.trans th)
  · intro x y
    have c1:=hurwitz_taper_lipschitz ep l u (x.1/A) (y.1/A)
    have c2:=hurwitz_taper_lipschitz ep j t (v x/B) (v y/B)
    rw [←sub_div,abs_div,abs_of_pos ap] at c1
    rw [←sub_div,abs_div,abs_of_pos bp,diff] at c2
    change ‖((a x*b x:ℝ):ℂ)-((a y*b y:ℝ):ℂ)‖≤_
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,show a x*b x-a y*b y=(a x-a y)*b x+a y*(b x-b y) by ring]
    apply (abs_add_le ..).trans;rw [abs_mul,abs_mul,abs_of_nonneg (taper_bd ..).1,abs_of_nonneg (show 0≤a y from (taper_bd ..).1)]
    have m1:|a x-a y| * (b x)≤(|x.1-y.1|/A)/ε:=(mul_le_mul_of_nonneg_left (taper_bd j t ε (v x/B)).2 (abs_nonneg (a x-a y))).trans (by simpa only [mul_one] using c1)
    have m2:a y*|b x-b y|≤(|x.2-y.2|/B)/ε:=(mul_le_mul_of_nonneg_right (taper_bd l u ε (y.1/A)).2 (abs_nonneg (b x-b y))).trans (by simpa only [one_mul] using c2)
    exact (add_le_add m1 m2).trans_eq (by ring)
  · intro x h q v w
    change ((hurwitzBoxTaper _ _ _ _*hurwitzBoxTaper _ _ _ _:ℝ):ℂ)=_
    rw [hurwitz_taper_interior ep h q,hurwitz_taper_interior ep v w,one_mul,Complex.ofReal_one]

end YoungWu
end

-- HeckeWindowBudget
section
open Real MeasureTheory Set
open scoped Classical MatrixGroups ENNReal YoungWu.HurwitzOrbit
namespace YoungWu

theorem hurwitz_tapered_box_parameters :
    ∃Z:ℝ,0≤Z ∧ ∀{P A B ε l u j t:ℝ},1≤P→0<A→0<B→0<ε→ε≤1→2/P≤A*B→A*B≤P→
    1≤l→u≤2→1/2≤j→t≤1→∀s neg:Bool,
    let f:=hurwitzSmoothSignedRow s (hurwitzBoxCutoff neg A B ε l u j t)
    ∃R:HurwitzSmoothRowBox f,R.A=A ∧ R.B=B ∧ R.cap≤Z*P^3 ∧ R.rate≤Z*P^4/ε:=by
  obtain ⟨D,d0,W⟩:=hurwitz_signed_box_polynomial
  refine ⟨396*D,by positivity,?_⟩
  intro P A B ε l u j t p1 ap bp ep e1 plo phi ll uh jl th s neg
  have pp:0<P:=zero_lt_one.trans_le p1
  let χ:=hurwitzBoxCutoff neg A B ε l u j t
  obtain ⟨me,cap,supp,lip,_⟩:=hurwitz_box_cutoff_data ap bp ep ll uh jl th neg
  obtain ⟨R,ra,rb,rm,rl⟩:=W p1 ap bp (inv_pos.mpr ep).le plo χ me cap supp lip s
  have bd:((2*⌈4*A*B⌉₊+1:ℕ):ℝ)≤11*P:=by
    push_cast
    have cv:=Nat.ceil_lt_add_one (show 0≤4*A*B by positivity)
    linarith only [cv,phi,p1]
  refine ⟨R,ra,rb,?_,?_⟩
  · dsimp only [HurwitzSmoothRowBox.cap];rw [ra,rb,rm]
    apply (mul_le_mul_of_nonneg_right bd (by positivity:0≤D*P^2)).trans
    nlinarith only [mul_nonneg d0 (pow_nonneg pp.le 3)]
  · dsimp only [HurwitzSmoothRowBox.rate];rw [ra,rb,rl]
    apply (le_div_iff₀ ep).mpr
    have le1:ε*(ε⁻¹+2*A*B)≤3*P:=by
      rw [mul_add,mul_inv_cancel₀ ep.ne']
      have eab:=mul_le_mul_of_nonneg_right e1 (mul_nonneg ap.le bp.le)
      nlinarith only [eab,p1,phi]
    calc
      _ = (12*((2*⌈4*A*B⌉₊+1:ℕ):ℝ))*(D*P^2)*(ε*(ε⁻¹+2*A*B)):=by ring
      _ ≤ (12*(11*P))*(D*P^2)*(3*P):=by gcongr
      _ = _:=by ring

theorem hurwitz_hecke_window_budget (p:ℕ) [Fact p.Prime] (κ:HurwitzRealSL→ℝ≥0∞) (km:Measurable κ)
    (one:(∫⁻x,κ x ∂hurwitzProbabilityHaar)=1)
    {P ε Z δ:ℝ} (z0:0≤Z) (p1:1≤P) (ep:0<ε) (dn:0≤δ)
    (f h:(ℝ×ℝ)→ℂ) (F:HurwitzSmoothRowBox f) (H:HurwitzSmoothRowBox h)
    (fc:F.cap≤Z*P^3) (hc:H.cap≤Z*P^3) (fr:F.rate≤Z*P^4/ε) (hr:H.rate≤Z*P^4/ε)
    (perturb:∀x,κ x≠0→HurwitzRowPerturbation F.A F.B δ x ∧ HurwitzRowPerturbation H.A H.B δ x):
    let Φ:=fun g=>hurwitzPrimitiveSiegel f g*hurwitzPrimitiveSiegel h g
    let V:=hurwitzHeckeQuotientAverage p (hurwitzSLPeriod κ)
    (∫⁻x in hurwitzFrameDomain,V x*V x ∂hurwitzProbabilityHaar)≠⊤ →
    ‖hurwitzHeckeComplexAverage p Φ 1-(∫x in hurwitzFrameDomain,Φ x ∂hurwitzProbabilityHaar)‖≤
      2*Z^2*P^7*(δ/ε) + Z^2*P^6*sqrt (∫x in hurwitzFrameDomain,((V x).toReal-1)^2 ∂hurwitzProbabilityHaar):=by
  intro Φ V sq
  have f0:0≤F.cap:=by dsimp [HurwitzSmoothRowBox.cap];positivity [F.m0]
  have h0:0≤H.cap:=by dsimp [HurwitzSmoothRowBox.cap];positivity [H.m0]
  have r0:0≤H.rate:=by dsimp [HurwitzSmoothRowBox.rate];positivity [H.l0]
  have pp:0<P:=zero_lt_one.trans_le p1
  have b:=hurwitz_hecke_product_smoothing p κ km one f h F H dn perturb sq
  apply b.trans
  have m1:=mul_le_mul fr hc h0 (by positivity)
  have m2:=mul_le_mul fc hr r0 (by positivity)
  have m3:=mul_le_mul fc hc h0 (by positivity)
  calc
    _ ≤ ((Z*P^4/ε)*(Z*P^3)+(Z*P^3)*(Z*P^4/ε))*δ+
        ((Z*P^3)*(Z*P^3))*sqrt (∫x in hurwitzFrameDomain,((V x).toReal-1)^2 ∂hurwitzProbabilityHaar):=by
          apply add_le_add (mul_le_mul_of_nonneg_right (add_le_add m1 m2) dn)
          exact mul_le_mul_of_nonneg_right m3 (sqrt_nonneg _)
    _ = _:=by ring

end YoungWu
end

-- HaarReflectedRows
section
open Real Matrix MeasureTheory Set
open scoped Classical MatrixGroups YoungWu.HurwitzOrbit
namespace YoungWu

noncomputable def hurwitzReflectFrame (g:SL(2,ℝ)):SL(2,ℝ):=⟨!![g 0 0,-g 0 1;-g 1 0,g 1 1],by
  rw [Matrix.det_fin_two_of];simpa only [neg_mul_neg,Matrix.det_fin_two] using g.property⟩

noncomputable def hurwitzReflectRow (v:ℝ×ℝ):ℝ×ℝ:=(v.1,-v.2)

private theorem reflected (g:SL(2,ℝ)):hurwitzReflectFrame (hurwitzReflectFrame g)=g:=by
  apply Subtype.ext;apply Matrix.ext;intro i j
  fin_cases i <;> fin_cases j <;> simp [hurwitzReflectFrame]

private theorem reflect_meas:Measurable hurwitzReflectFrame:=by
  have e (i j:Fin 2):Measurable (fun g:SL(2,ℝ)=>g.1 i j):=(measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_subtype_coe)
  apply Measurable.subtype_mk;apply measurable_pi_iff.mpr;intro i;apply measurable_pi_iff.mpr;intro j
  fin_cases i <;> fin_cases j
  exact e 0 0
  exact (e 0 1).neg
  exact (e 1 0).neg
  exact e 1 1

private def coord_flip (z:HurwitzFramePoint):HurwitzFramePoint:=((-z.1.1,z.1.2),-z.2)

private theorem coords (g:SL(2,ℝ)):hurwitzFrameCoords (hurwitzReflectFrame g)=coord_flip (hurwitzFrameCoords g):=by
  refine Prod.ext ?_ ?_
  · rfl
  · change (g 0 0*(-g 1 0)+(-g 0 1)*g 1 1)/((-g 1 0)^2+(g 1 1)^2) = -((g 0 0*g 1 0+g 0 1*g 1 1)/((g 1 0)^2+(g 1 1)^2));ring

theorem hurwitz_probability_reflect_frame:MeasurePreserving hurwitzReflectFrame hurwitzProbabilityHaar hurwitzProbabilityHaar:=by
  have p:MeasurePreserving coord_flip volume volume:=
    ((Measure.measurePreserving_neg (volume:Measure ℝ)).prod (MeasurePreserving.id (volume:Measure ℝ))).prod (Measure.measurePreserving_neg (volume:Measure ℝ))
  have eq:hurwitzReflectFrame ∘ hurwitzRealFrame=ᵐ[volume] hurwitzRealFrame ∘ coord_flip:=by
    filter_upwards [show ∀ᵐ z:HurwitzFramePoint ∂volume,z.1≠(0,0) by
      exact (Measure.quasiMeasurePreserving_fst (μ:=volume) (ν:=volume)).ae (show ∀ᵐ v:ℝ×ℝ ∂volume,v≠(0,0) by simp [ae_iff])] with z nz
    change hurwitzReflectFrame (hurwitzRealFrame z)=hurwitzRealFrame (coord_flip z)
    rw [←hurwitz_real_frame_coordinates (hurwitzReflectFrame (hurwitzRealFrame z)),coords,hurwitz_frame_coordinates_real z nz]
  refine ⟨reflect_meas,?_⟩
  rw [hurwitzProbabilityHaar,Measure.map_smul,hurwitzRealHaar,Measure.map_map reflect_meas hurwitz_frame_measurable,Measure.map_congr eq,
    ←Measure.map_map hurwitz_frame_measurable p.measurable,p.map_eq]
  exact reflect_meas.aemeasurable

theorem hurwitz_reflected_domain (g:SL(2,ℝ)):hurwitzReflectFrame g∈hurwitzFrameDomain ↔ g∈hurwitzFrameDomain:=by
  let r:=hurwitzReflectFrame g
  have a:=hurwitz_frame_base_coordinates r
  have b:=hurwitz_frame_base_coordinates g
  have re:(hurwitzFrameBase r).re= -(hurwitzFrameBase g).re:=a.1.trans ((congrArg Prod.snd (coords g)).trans (congrArg Neg.neg b.1.symm))
  have im:(hurwitzFrameBase r).im=(hurwitzFrameBase g).im:=by rw [a.2,b.2];change 1/((-g 1 0)^2+(g 1 1)^2)=_;ring
  have ns:Complex.normSq (hurwitzFrameBase r:ℂ)=Complex.normSq (hurwitzFrameBase g:ℂ):=by
    change (hurwitzFrameBase r).re*(hurwitzFrameBase r).re+(hurwitzFrameBase r).im*(hurwitzFrameBase r).im=_
    rw [re,im,neg_mul_neg];rfl
  change (1<Complex.normSq (hurwitzFrameBase r:ℂ) ∧ |(hurwitzFrameBase r).re|<1/2) ∧ 0<g 1 1 ↔ _
  rw [ns,re,abs_neg];rfl

theorem hurwitz_reflected_quotient_integral (Φ:SL(2,ℝ)→ℂ):
    (∫g in hurwitzFrameDomain,Φ (hurwitzReflectFrame g) ∂hurwitzProbabilityHaar)=∫g in hurwitzFrameDomain,Φ g ∂hurwitzProbabilityHaar:=by
  let E:SL(2,ℝ) ≃ᵐ SL(2,ℝ):=⟨⟨hurwitzReflectFrame,hurwitzReflectFrame,reflected,reflected⟩,reflect_meas,reflect_meas⟩
  have eq:hurwitzFrameDomain.indicator Φ ∘ hurwitzReflectFrame=hurwitzFrameDomain.indicator (fun g=>Φ (hurwitzReflectFrame g)):=by
    funext g;by_cases h:g∈hurwitzFrameDomain
    · exact (indicator_of_mem ((hurwitz_reflected_domain _).mpr h) Φ).trans (indicator_of_mem h (fun u=>Φ (hurwitzReflectFrame u))).symm
    · exact (indicator_of_notMem (fun q=>h ((hurwitz_reflected_domain _).mp q)) Φ).trans (indicator_of_notMem h (fun u=>Φ (hurwitzReflectFrame u))).symm
  rw [←integral_indicator hurwitz_frame_domain_measurable,←integral_indicator hurwitz_frame_domain_measurable,←eq]
  exact hurwitz_probability_reflect_frame.integral_comp E.measurableEmbedding _

theorem hurwitz_reflected_siegel (f:(ℝ×ℝ)→ℂ) (g:SL(2,ℝ)):hurwitzPrimitiveSiegel f (hurwitzReflectFrame g)=hurwitzPrimitiveSiegel (f ∘ hurwitzReflectRow) g:=by
  let Q:HurwitzPrimitiveVector→HurwitzPrimitiveVector:=fun v=>⟨(v.val.1,-v.val.2),v.property.neg_right⟩
  have invol (v:HurwitzPrimitiveVector):Q (Q v)=v:=Subtype.ext (Prod.ext rfl (neg_neg _))
  let E:HurwitzPrimitiveVector≃HurwitzPrimitiveVector:=⟨Q,Q,invol,invol⟩
  unfold hurwitzPrimitiveSiegel
  rw [←E.tsum_eq (fun v:HurwitzPrimitiveVector=>(f ∘ hurwitzReflectRow) (hurwitzModularRow g v.val))]
  apply tsum_congr;intro v;apply congrArg f;apply Prod.ext
  · change (v.val.1:ℝ)*g 1 1+(v.val.2:ℝ)*(-g 0 1)=(v.val.1:ℝ)*g 1 1+((-v.val.2:ℤ):ℝ)*g 0 1
    push_cast;ring
  · change (v.val.1:ℝ)*(-g 1 0)+(v.val.2:ℝ)*g 0 0= -((v.val.1:ℝ)*g 1 0+((-v.val.2:ℤ):ℝ)*g 0 0)
    push_cast;ring

end YoungWu
end

-- SignedHaarCovariance
section
open Real Matrix Set MeasureTheory
open scoped Classical MatrixGroups YoungWu.HurwitzOrbit
namespace YoungWu

noncomputable def hurwitzPrimitiveCovariance (f h:(ℝ×ℝ)→ℂ):ℂ:=
  (∫g in hurwitzFrameDomain,hurwitzPrimitiveSiegel f g*hurwitzPrimitiveSiegel h g ∂hurwitzProbabilityHaar)-
  (∫g in hurwitzFrameDomain,hurwitzPrimitiveSiegel f g ∂hurwitzProbabilityHaar)*(∫g in hurwitzFrameDomain,hurwitzPrimitiveSiegel h g ∂hurwitzProbabilityHaar)

theorem hurwitz_primitive_covariance_reflect (f h:(ℝ×ℝ)→ℂ):
    hurwitzPrimitiveCovariance f (h ∘ hurwitzReflectRow)=hurwitzPrimitiveCovariance (f ∘ hurwitzReflectRow) h:=by
  let D:=hurwitzFrameDomain
  let μ:=hurwitzProbabilityHaar
  have both: (∫g in D,hurwitzPrimitiveSiegel f g * hurwitzPrimitiveSiegel (h ∘ hurwitzReflectRow) g ∂μ)=
      ∫g in D,hurwitzPrimitiveSiegel (f ∘ hurwitzReflectRow) g * hurwitzPrimitiveSiegel h g ∂μ:=by
    rw [←hurwitz_reflected_quotient_integral (fun g=>hurwitzPrimitiveSiegel f g*hurwitzPrimitiveSiegel (h ∘ hurwitzReflectRow) g)]
    simp_rw [hurwitz_reflected_siegel,show (h ∘ hurwitzReflectRow) ∘ hurwitzReflectRow=h from by funext x; simp [Function.comp,hurwitzReflectRow]]
    rfl
  have one (F:(ℝ×ℝ)→ℂ):(∫g in D,hurwitzPrimitiveSiegel F g ∂μ)=∫g in D,hurwitzPrimitiveSiegel (F ∘ hurwitzReflectRow) g ∂μ:=by
    rw [←hurwitz_reflected_quotient_integral (hurwitzPrimitiveSiegel F)];simp only [hurwitz_reflected_siegel]
    rfl
  unfold hurwitzPrimitiveCovariance
  rw [both,one f,←one h]

theorem hurwitz_signed_opposite_covariance_uniform :
    ∃D:ℝ,0≤D ∧ ∀K:ℝ,1≤K →
    ∃C:ℝ,0≤C ∧ C≤D*K^5 ∧ ∀{T a b M:ℝ},2*K^2≤T → 1/K≤a → a≤b → b≤K → 0≤M →
    ∀S:Set ℝ,MeasurableSet S → S⊆Set.Icc (1/K) K → ∀ω:ℝ→ℝ→ℂ,Measurable (Function.uncurry ω) →
    (∀d c,‖ω d c‖≤M) → (∀d c,ω d c≠0 → d∈Set.Icc (1/K) K ∧ |c|≤K) → ∀s neg:Bool,
    let B:=hurwitzOppositePlaneRow T a b S s
    ‖hurwitzPrimitiveCovariance (Function.uncurry ω) (if neg then B ∘ hurwitzReflectRow else B)‖≤
     M*((6/π^2)*(C*(3+log (2*T*K^2))/T)*volume.real S)*volume.real (Set.Icc (-K) K)*volume.real (Set.Icc (1/K) K):=by
  obtain ⟨D,d0,all⟩:=hurwitz_opposite_siegel_covariance_uniform
  refine ⟨D,d0,?_⟩
  intro K k1
  obtain ⟨C,c0,cost,H⟩:=all K k1
  refine ⟨C,c0,cost,?_⟩
  intro T a b M big al ab bh m0 S sm sub ω om bound supp s neg B
  cases neg
  · exact H big al ab bh m0 S sm sub ω om bound supp s
  · change ‖hurwitzPrimitiveCovariance (Function.uncurry ω) (B ∘ hurwitzReflectRow)‖≤_
    rw [hurwitz_primitive_covariance_reflect]
    let V:=fun d c:ℝ=>ω d (-c)
    have me:Measurable (Function.uncurry V):=om.comp (measurable_fst.prodMk measurable_snd.neg)
    exact H big al ab bh m0 S sm sub V me (fun d c=>bound d (-c)) (fun d c h=>by simpa only [abs_neg] using supp d (-c) h) s

end YoungWu
end

-- HeckeCenteredSmoothing
section
open Real Finset Set MeasureTheory Filter
open scoped Classical MatrixGroups ENNReal YoungWu.HurwitzOrbit
namespace YoungWu

private theorem mean_cap (p:ℕ) [Fact p.Prime] (Φ:HurwitzRealSL→ℂ) {M:ℝ} (bd:∀g,‖Φ g‖≤M):
    ‖hurwitzHeckeComplexAverage p Φ 1‖≤M:=by
  unfold hurwitzHeckeComplexAverage
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  calc
    _ ≤ ((p:ℝ)+1)⁻¹*(∑_i:HurwitzHeckeLine p,M):=by
      exact mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (sum_le_sum (fun i _=>bd _))) (by positivity)
    _ = _:=by simp [HurwitzHeckeLine,ZMod.card];field_simp

private theorem haar_cap (Φ:HurwitzRealSL→ℂ) {M:ℝ} (bd:∀g,‖Φ g‖≤M):
    ‖∫g in hurwitzFrameDomain,Φ g ∂hurwitzProbabilityHaar‖≤M:=by
  let μ:=hurwitzProbabilityHaar.restrict hurwitzFrameDomain
  let _ : IsProbabilityMeasure μ:=⟨by simpa only [μ,Measure.restrict_apply_univ] using hurwitz_probability_domain⟩
  simpa only [probReal_univ,mul_one] using (norm_integral_le_of_norm_le_const (μ:=μ) (Eventually.of_forall bd))

private theorem row_smooth (p:ℕ) [Fact p.Prime] (κ:HurwitzRealSL→ℝ≥0∞) (km:Measurable κ)
    (one:(∫⁻x,κ x ∂hurwitzProbabilityHaar)=1)
    {f:(ℝ×ℝ)→ℂ} (F:HurwitzSmoothRowBox f) {δ:ℝ} (dn:0≤δ)
    (perturb:∀x,κ x≠0→HurwitzRowPerturbation F.A F.B δ x):
    let V:=hurwitzHeckeQuotientAverage p (hurwitzSLPeriod κ)
    let Pf:=hurwitzPrimitiveSiegel f
    (∫⁻x in hurwitzFrameDomain,V x*V x ∂hurwitzProbabilityHaar)≠⊤ →
    ‖hurwitzHeckeComplexAverage p Pf 1-(∫x in hurwitzFrameDomain,Pf x ∂hurwitzProbabilityHaar)‖≤
      F.rate*δ+F.cap*sqrt (∫x in hurwitzFrameDomain,((V x).toReal-1)^2 ∂hurwitzProbabilityHaar):=by
  intro V Pf sq
  apply hurwitz_hecke_smoothing p κ km one Pf (hurwitz_primitive_siegel_measurable F.measurable) (hurwitz_primitive_siegel_invariant f)
    (M:=F.cap) (hurwitz_primitive_siegel_norm F.ap F.m0 f F.bound F.support) _ sq
  intro x hx
  apply hurwitz_hecke_frame_oscillation
  exact hurwitz_siegel_row_oscillation F.ap F.bp dn F.l0 f F.support F.lipschitz (perturb x hx)

theorem hurwitz_hecke_centered_smoothing (p:ℕ) [Fact p.Prime] (κ:HurwitzRealSL→ℝ≥0∞) (km:Measurable κ)
    (one:(∫⁻x,κ x ∂hurwitzProbabilityHaar)=1)
    {P ε Z δ:ℝ} (z0:0≤Z) (p1:1≤P) (ep:0<ε) (dn:0≤δ)
    (f h:(ℝ×ℝ)→ℂ) (F:HurwitzSmoothRowBox f) (H:HurwitzSmoothRowBox h)
    (fc:F.cap≤Z*P^3) (hc:H.cap≤Z*P^3) (fr:F.rate≤Z*P^4/ε) (hr:H.rate≤Z*P^4/ε)
    (perturb:∀x,κ x≠0→HurwitzRowPerturbation F.A F.B δ x ∧ HurwitzRowPerturbation H.A H.B δ x):
    let Q:=fun (ψ:HurwitzRealSL→ℂ)=>hurwitzHeckeComplexAverage p ψ 1
    let V:=hurwitzHeckeQuotientAverage p (hurwitzSLPeriod κ)
    let X:=hurwitzPrimitiveSiegel f
    let Y:=hurwitzPrimitiveSiegel h
    (∫⁻x in hurwitzFrameDomain,V x*V x ∂hurwitzProbabilityHaar)≠⊤ →
    ‖(Q (fun g=>X g*Y g)-Q X*Q Y)-hurwitzPrimitiveCovariance f h‖≤
      4*Z^2*P^7*(δ/ε)+3*Z^2*P^6*sqrt (∫x in hurwitzFrameDomain,((V x).toReal-1)^2 ∂hurwitzProbabilityHaar):=by
  intro Q V X Y sq
  let A:=fun (ψ:HurwitzRealSL→ℂ)=>∫x in hurwitzFrameDomain,ψ x ∂hurwitzProbabilityHaar
  let u:=fun g=>X g*Y g
  let v:=sqrt (∫x in hurwitzFrameDomain,((V x).toReal-1)^2 ∂hurwitzProbabilityHaar)
  have v0:0≤v:=sqrt_nonneg _
  have pp:0<P:=zero_lt_one.trans_le p1
  have joint:‖Q u-A u‖≤2*Z^2*P^7*(δ/ε)+Z^2*P^6*v:=
    hurwitz_hecke_window_budget p κ km one z0 p1 ep dn f h F H fc hc fr hr perturb sq
  have dx:‖Q X-A X‖≤(Z*P^4/ε)*δ+(Z*P^3)*v:=
    (row_smooth p κ km one F dn (fun x hx=>(perturb x hx).1) sq).trans (add_le_add (mul_le_mul_of_nonneg_right fr dn) (mul_le_mul_of_nonneg_right fc v0))
  have dy:‖Q Y-A Y‖≤(Z*P^4/ε)*δ+(Z*P^3)*v:=
    (row_smooth p κ km one H dn (fun x hx=>(perturb x hx).2) sq).trans (add_le_add (mul_le_mul_of_nonneg_right hr dn) (mul_le_mul_of_nonneg_right hc v0))
  have ax:‖A X‖≤Z*P^3:=(haar_cap X (hurwitz_primitive_siegel_norm F.ap F.m0 f F.bound F.support)).trans fc
  have qy:‖Q Y‖≤Z*P^3:=(mean_cap p Y (hurwitz_primitive_siegel_norm H.ap H.m0 h H.bound H.support)).trans hc
  change ‖(Q u-Q X*Q Y)-(A u-A X*A Y)‖≤_
  rw [show (Q u-Q X*Q Y)-(A u-A X*A Y)=(Q u-A u)-((Q X-A X)*Q Y+A X*(Q Y-A Y)) by ring]
  apply (norm_sub_le ..).trans
  apply (add_le_add joint (norm_add_le ..)).trans
  rw [norm_mul,norm_mul]
  apply (add_le_add_right (add_le_add (mul_le_mul dx qy (norm_nonneg _) (by positivity))
    (mul_le_mul ax dy (norm_nonneg _) (by positivity))) _).trans_eq
  dsimp only [v];ring

end YoungWu
end

-- OrbitGainDifference
section
open Real Finset MeasureTheory Filter
open scoped Classical MatrixGroups ENNReal YoungWu.HurwitzOrbit
namespace YoungWu

local instance : Countable HurwitzIntMatrix := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
local instance : Countable HurwitzIntSL := Subtype.val_injective.countable
private instance gamma_meas : MeasurableConstSMul HurwitzIntSL HurwitzRealSL :=
  ⟨fun γ => measurable_const_mul (hurwitzHeckeRealEmbedding γ)⟩
private instance gamma_inv : SMulInvariantMeasure HurwitzIntSL HurwitzRealSL hurwitzProbabilityHaar :=
  ⟨fun γ _ hs => (measurePreserving_mul_left hurwitzProbabilityHaar (hurwitzHeckeRealEmbedding γ)).measure_preimage hs.nullMeasurableSet⟩

private theorem right_preserving (x : HurwitzRealSL) :
    MeasurePreserving (fun g : HurwitzRealSL => g*x) hurwitzProbabilityHaar hurwitzProbabilityHaar := by
  refine ⟨measurable_mul_const x, ?_⟩
  rw [hurwitzProbabilityHaar,Measure.map_smul _ (measurable_mul_const x).aemeasurable,(hurwitz_real_haar_right x).map_eq]

theorem hurwitz_orbit_right_mean (Φ : HurwitzRealSL → ℂ)
    (inv : ∀ γ : HurwitzIntSL, ∀ g, Φ (γ • g) = Φ g) (x : HurwitzRealSL) :
    (∫ g in hurwitzFrameDomain, Φ (g*x) ∂hurwitzProbabilityHaar) =
      ∫ g in hurwitzFrameDomain, Φ g ∂hurwitzProbabilityHaar := by
  have fd := hurwitz_probability_fundamental.image_of_equiv (Equiv.mulRight x)
    (right_preserving x⁻¹).quasiMeasurePreserving (Equiv.refl HurwitzIntSL)
    (fun γ g => mul_assoc (hurwitzHeckeRealEmbedding γ) g x)
  rw [← (right_preserving x).setIntegral_image_emb (measurableEmbedding_mulRight x) Φ hurwitzFrameDomain]
  exact fd.setIntegral_eq hurwitz_probability_fundamental inv

noncomputable def hurwitzOrbitDiff (x : HurwitzRealSL) (Φ : HurwitzRealSL → ℂ)
    (g : HurwitzRealSL) : ℂ := Φ (g*x) - Φ g

def HurwitzOrbitDifferences (Ω : Set HurwitzRealSL) (δ : ℝ) :
    ℕ → ℝ → (HurwitzRealSL → ℂ) → Prop
  | 0, M, Φ => ∀ g, ‖Φ g‖ ≤ M
  | n+1, M, Φ => (∀ g, ‖Φ g‖ ≤ M) ∧
      ∀ x ∈ Ω, HurwitzOrbitDifferences Ω δ n (M*δ) (hurwitzOrbitDiff x Φ)

variable {Ω : Set HurwitzRealSL} {δ M N : ℝ} {n : ℕ} {Φ Ψ : HurwitzRealSL → ℂ}

theorem HurwitzOrbitDifferences.bound (h : HurwitzOrbitDifferences Ω δ n M Φ) :
    ∀ g, ‖Φ g‖ ≤ M := by
  cases n <;> rw [HurwitzOrbitDifferences] at h
  · exact h
  · exact h.1

theorem HurwitzOrbitDifferences.nonneg (h : HurwitzOrbitDifferences Ω δ n M Φ) :
    0 ≤ M := (norm_nonneg _).trans (h.bound 1)

theorem HurwitzOrbitDifferences.mono (h : HurwitzOrbitDifferences Ω δ n M Φ)
    (d : 0 ≤ δ) (le : M ≤ N) : HurwitzOrbitDifferences Ω δ n N Φ := by
  induction n generalizing Φ M N with
  | zero => exact fun g => (h.bound g).trans le
  | succ n ih =>
    rw [HurwitzOrbitDifferences] at h ⊢
    exact ⟨fun g => (h.1 g).trans le, fun x hx => ih (h.2 x hx) (mul_le_mul_of_nonneg_right le d)⟩

theorem HurwitzOrbitDifferences.lower (h : HurwitzOrbitDifferences Ω δ (n+1) M Φ) :
    HurwitzOrbitDifferences Ω δ n M Φ := by
  induction n generalizing Φ M with
  | zero => exact h.bound
  | succ n ih =>
    rw [HurwitzOrbitDifferences] at h ⊢
    exact ⟨h.1, fun x hx => ih (h.2 x hx)⟩

theorem HurwitzOrbitDifferences.smul (h : HurwitzOrbitDifferences Ω δ n M Φ) {c : ℝ}
    (cp : 0 ≤ c) : HurwitzOrbitDifferences Ω δ n (c*M) (fun g => c • Φ g) := by
  have bd (g) : ‖c • Φ g‖ ≤ c*M := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg cp]
    exact mul_le_mul_of_nonneg_left (h.bound g) cp
  induction n generalizing M Φ with
  | zero => exact bd
  | succ n ih =>
    rw [HurwitzOrbitDifferences] at h ⊢
    refine ⟨bd,fun x hx => ?_⟩
    rw [mul_assoc,show hurwitzOrbitDiff x (fun g => c • Φ g) =
        (fun g => c • hurwitzOrbitDiff x Φ g) from funext fun _ => (smul_sub ..).symm]
    exact ih (h.2 x hx) (fun g => by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg cp]
      exact mul_le_mul_of_nonneg_left ((h.2 x hx).bound g) cp)

theorem HurwitzOrbitDifferences.add (h : HurwitzOrbitDifferences Ω δ n M Φ)
    (k : HurwitzOrbitDifferences Ω δ n N Ψ) :
    HurwitzOrbitDifferences Ω δ n (M+N) (fun g => Φ g+Ψ g) := by
  induction n generalizing M N Φ Ψ with
  | zero => exact fun g => (norm_add_le ..).trans (add_le_add (h.bound g) (k.bound g))
  | succ n ih =>
    rw [HurwitzOrbitDifferences] at h k ⊢
    refine ⟨fun g => (norm_add_le ..).trans (add_le_add (h.1 g) (k.1 g)),fun x hx => ?_⟩
    rw [add_mul, show hurwitzOrbitDiff x (fun g => Φ g+Ψ g) =
        (fun g => hurwitzOrbitDiff x Φ g+hurwitzOrbitDiff x Ψ g) by
      funext g; unfold hurwitzOrbitDiff; ring]
    exact ih (h.2 x hx) (k.2 x hx)

theorem HurwitzOrbitDifferences.mul (h : HurwitzOrbitDifferences Ω δ n M Φ)
    (k : HurwitzOrbitDifferences Ω δ n N Ψ) (d : 0 ≤ δ) (s : δ ≤ 1) :
    HurwitzOrbitDifferences Ω δ n (3^n*M*N) (fun g => Φ g*Ψ g) := by
  induction n generalizing M N Φ Ψ with
  | zero =>
    rw [pow_zero,one_mul]
    intro g; rw [norm_mul]
    exact mul_le_mul (h.bound g) (k.bound g) (norm_nonneg _) h.nonneg
  | succ n ih =>
    have m := h.nonneg
    have v := k.nonneg
    have h' := h.lower
    have k' := k.lower
    rw [HurwitzOrbitDifferences] at h k ⊢
    constructor
    · intro g
      rw [norm_mul]
      apply (mul_le_mul (h.1 g) (k.1 g) (norm_nonneg _) m).trans
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left m (one_le_pow₀ (by norm_num))) v
    intro x hx
    have a := ih (h.2 x hx) k'
    have b := ih h' (k.2 x hx)
    have c := ih (h.2 x hx) (k.2 x hx)
    rw [show hurwitzOrbitDiff x (fun g => Φ g*Ψ g) =
        (fun g => hurwitzOrbitDiff x Φ g*Ψ g+Φ g*hurwitzOrbitDiff x Ψ g+
          hurwitzOrbitDiff x Φ g*hurwitzOrbitDiff x Ψ g) by
      funext g; unfold hurwitzOrbitDiff; ring]
    apply ((a.add b).add c).mono d
    rw [pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_left s (show 0 ≤ 3^n*M*N*δ by positivity)]

private theorem diff_mean (pm : Measurable Φ)
    (inv : ∀ γ : HurwitzIntSL, ∀ g, Φ (γ • g) = Φ g) (bound : ∀ g, ‖Φ g‖ ≤ M)
    (x : HurwitzRealSL) :
    (∫ g in hurwitzFrameDomain, hurwitzOrbitDiff x Φ g ∂hurwitzProbabilityHaar) = 0 := by
  let m := hurwitzProbabilityHaar.restrict hurwitzFrameDomain
  let _ : IsProbabilityMeasure m := ⟨by simpa only [m,Measure.restrict_apply_univ] using hurwitz_probability_domain⟩
  have a : Integrable (fun g => Φ (g*x)) m :=
    (integrable_const M).mono' (pm.comp (measurable_mul_const x)).aestronglyMeasurable (Eventually.of_forall (fun _ => bound _))
  have b : Integrable Φ m := (integrable_const M).mono' pm.aestronglyMeasurable (Eventually.of_forall bound)
  unfold hurwitzOrbitDiff
  rw [integral_sub a b,hurwitz_orbit_right_mean Φ inv x,sub_self]

end YoungWu
end

-- OrbitGainRow
section
open Real MeasureTheory Set
open scoped Classical MatrixGroups ContDiff YoungWu.HurwitzOrbit
namespace YoungWu

noncomputable def hurwitzOrbitCoordinates (A B : ℝ) (z : HurwitzOrbitPlane) :
    HurwitzOrbitPlane := (z.1/A,z.2/B)

noncomputable def hurwitzOrbitScaledTest (A B : ℝ) (f : HurwitzOrbitPlane → ℂ) (z : HurwitzOrbitPlane) : ℂ :=
  f (hurwitzOrbitCoordinates A B z)

noncomputable def hurwitzOrbitMatrixStep (A B δ : ℝ) (u : HurwitzRealSL) : HurwitzOrbitStep :=
  (δ,((u 1 1-1)/δ,B*u 0 1/(A*δ)),(A*u 1 0/(B*δ),(u 0 0-1)/δ))

theorem hurwitz_orbit_matrix_box {A B δ : ℝ} (ap : 0 < A) (bp : 0 < B)
    (d : 0 < δ) (s : δ ≤ 1) {u : HurwitzRealSL} (h : HurwitzRowPerturbation A B δ u) :
    hurwitzOrbitMatrixStep A B δ u ∈ hurwitzOrbitStepBox := by
  have b {x y : ℝ} (yp : 0 < y) (v : |x| ≤ y) : -1 ≤ x/y ∧ x/y ≤ 1 := by
    apply abs_le.mp
    rw [abs_div,abs_of_pos yp]
    exact (div_le_one yp).mpr v
  have m := b d h.2.1
  have n := b d h.1
  have r := b (mul_pos ap d) (show |B*u 0 1| ≤ A*δ by rw [abs_mul,abs_of_pos bp];exact h.2.2.1)
  have t := b (mul_pos bp d) (show |A*u 1 0| ≤ B*δ by rw [abs_mul,abs_of_pos ap];exact h.2.2.2)
  exact ⟨⟨d.le,⟨m.1,r.1⟩,t.1,n.1⟩,s,⟨m.2,r.2⟩,t.2,n.2⟩

theorem hurwitz_orbit_next_row {A B δ : ℝ} (ap : 0 < A) (bp : 0 < B)
    (d : 0 < δ) (u g : HurwitzRealSL) (v : ℤ × ℤ) :
    hurwitzOrbitCoordinates A B (hurwitzModularRow (g*u) v) =
      hurwitzOrbitNext (hurwitzOrbitMatrixStep A B δ u)
        (hurwitzOrbitCoordinates A B (hurwitzModularRow g v)) := by
  apply Prod.ext <;>
    simp only [hurwitzOrbitCoordinates,hurwitzModularRow,hurwitzOrbitNext,hurwitzOrbitMatrixStep,
      hurwitzOrbitVelocity,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp <;> ring

theorem hurwitz_orbit_row_support {A B ρ : ℝ} (ap : 0 < A) (bp : 0 < B) (rp : 0 < ρ)
    {f : HurwitzOrbitPlane → ℂ} (hf : HurwitzOrbitInside ρ f) (z : HurwitzOrbitPlane)
    (nonzero : hurwitzOrbitScaledTest A B f z ≠ 0) :
    A ≤ z.1 ∧ z.1 ≤ 2*A ∧ |z.2| ≤ B := by
  obtain ⟨x,y,w⟩ := hf (hurwitzOrbitCoordinates A B z) nonzero
  change 1+ρ ≤ z.1/A at x
  change z.1/A ≤ 2-ρ at y
  change |z.2/B| ≤ 1-ρ at w
  rw [abs_div,abs_of_pos bp] at w
  exact ⟨(one_le_div ap).mp (by linarith), (div_le_iff₀ ap).mp (by linarith), (div_le_one bp).mp (by linarith)⟩

theorem hurwitz_orbit_row_difference {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B δ ρ : ℝ} (ap : 0 < A) (bp : 0 < B) (d : 0 < δ) (rp : 0 < ρ)
    (f : E × HurwitzOrbitPlane → ℂ) (hf : ContDiff ℝ ∞ f)
    (a : E) (scope : HurwitzOrbitInside ρ (fun z => f (a,z))) (u : HurwitzRealSL) :
    let q := hurwitzOrbitMatrixStep A B δ u
    hurwitzOrbitDiff u (hurwitzPrimitiveSiegel (hurwitzOrbitScaledTest A B (fun z => f (a,z)))) =
      (fun g => δ • hurwitzPrimitiveSiegel (hurwitzOrbitScaledTest A B
        (fun z => hurwitzOrbitSlope f ((a,q),z))) g) := by
  intro q
  let V := hurwitzOrbitScaledTest A B (fun z => f (a,z))
  have sm (g : HurwitzRealSL) : Summable (fun v : HurwitzPrimitiveVector => V (hurwitzModularRow g v.val)) := by
    apply summable_of_hasFiniteSupport
    apply ((hurwitz_primitive_window_finite g ap (B:=B)).preimage
      (f:=fun v : HurwitzPrimitiveVector => v.val) Subtype.val_injective.injOn).subset
    intro v hv
    exact ⟨v.property,hurwitz_orbit_row_support ap bp rp scope _ hv⟩
  funext g
  unfold hurwitzOrbitDiff hurwitzPrimitiveSiegel
  rw [← (sm (g*u)).tsum_sub (sm g), ← tsum_const_smul'']
  apply tsum_congr
  intro v
  dsimp only [V,hurwitzOrbitScaledTest]
  rw [hurwitz_orbit_next_row ap bp d]
  exact hurwitz_orbit_slope_difference f hf a q _

end YoungWu
end

-- OrbitGainFamily
section
open Real MeasureTheory Set
open scoped Classical MatrixGroups ContDiff YoungWu.HurwitzOrbit
namespace YoungWu

noncomputable def hurwitzOrbitRowCount (A B : ℝ) : ℝ := ((2*⌈4*A*B⌉₊+1:ℕ):ℝ)

private theorem family_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (ck : IsCompact K) (f : E × HurwitzOrbitPlane → ℂ) (hf : ContDiff ℝ ∞ f)
    {ρ : ℝ} (r : 0 < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ K, HurwitzOrbitInside ρ (fun z => f (a,z)) →
    ∀ {A B : ℝ}, 0 < A → 0 < B → ∀ g,
    ‖hurwitzPrimitiveSiegel (hurwitzOrbitScaledTest A B (fun z => f (a,z))) g‖ ≤
      hurwitzOrbitRowCount A B*C := by
  have c : IsCompact (Icc ((1:ℝ),(-1:ℝ)) (2,1)) := isCompact_Icc
  obtain ⟨L,l⟩ := (ck.prod c).exists_bound_of_continuousOn hf.continuous.continuousOn
  refine ⟨max L 0,le_max_right ..,fun a ha scope {A B} ap bp => ?_⟩
  have sup (z : HurwitzOrbitPlane) : ‖f (a,z)‖ ≤ max L 0 := by
    by_cases e : f (a,z) = 0
    · rw [e,norm_zero]; exact le_max_right ..
    obtain ⟨x,y,v⟩ := scope z e
    apply le_trans _ (le_max_left ..)
    exact l (a,z) ⟨ha,⟨by linarith,by linarith only [(abs_le.mp v).1,r]⟩,
      by linarith,by linarith only [(abs_le.mp v).2,r]⟩
  exact hurwitz_primitive_siegel_norm ap (le_max_right L 0) _
    (fun z => sup (hurwitzOrbitCoordinates A B z)) (hurwitz_orbit_row_support ap bp r scope)

theorem hurwitz_orbit_family_differences (n : ℕ) :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E],
    ∀ (K : Set E), IsCompact K → ∀ (f : E × HurwitzOrbitPlane → ℂ), ContDiff ℝ ∞ f →
    ∀ {ρ : ℝ}, 0 < ρ →
    ∃ C d₀ : ℝ, 0 ≤ C ∧ 0 < d₀ ∧ ∀ a ∈ K, HurwitzOrbitInside ρ (fun z => f (a,z)) →
    ∀ {A B δ : ℝ}, 0 < A → 0 < B → 0 < δ → δ ≤ d₀ →
    ∀ (Ω : Set HurwitzRealSL), (∀ u ∈ Ω, HurwitzRowPerturbation A B δ u) →
      HurwitzOrbitDifferences Ω δ n (hurwitzOrbitRowCount A B*C)
        (hurwitzPrimitiveSiegel (hurwitzOrbitScaledTest A B (fun z => f (a,z)))) := by
  induction n with
  | zero =>
    intro E _ _ K ck f hf ρ r
    obtain ⟨C,c,bd⟩ := family_bound K ck f hf r
    exact ⟨C,1,c,zero_lt_one,fun a ha scope {_ _ _} ap bp _ _ _ _ => bd a ha scope ap bp⟩
  | succ n ih =>
    intro E _ _ K ck f hf ρ r
    obtain ⟨C,c,bd⟩ := family_bound K ck f hf r
    have cq : IsCompact hurwitzOrbitStepBox := isCompact_Icc
    obtain ⟨D,e,m,ep,sub⟩ := ih _ (ck.prod cq) (hurwitzOrbitSlope f)
      (hurwitz_orbit_slope_smooth f hf) (show 0 < ρ/2 by positivity)
    refine ⟨max C D, min e (min (1/4) (ρ/12)), le_trans c (le_max_left ..), by positivity, ?_⟩
    intro a ha scope A B δ ap bp d small Ω pert
    have count : 0 ≤ hurwitzOrbitRowCount A B := by unfold hurwitzOrbitRowCount; positivity
    rw [HurwitzOrbitDifferences]
    refine ⟨fun g => (bd a ha scope ap bp g).trans (mul_le_mul_of_nonneg_left (le_max_left ..) count), ?_⟩
    intro u hu
    obtain ⟨de,small'⟩ := le_min_iff.mp small
    obtain ⟨dv,ds⟩ := le_min_iff.mp small'
    let q := hurwitzOrbitMatrixStep A B δ u
    have box : q ∈ hurwitzOrbitStepBox := hurwitz_orbit_matrix_box ap bp d (by linarith) (pert u hu)
    have v := hurwitz_orbit_slope_inside f hf a q box r d dv ds scope
    have row := (sub (a,q) ⟨ha,box⟩ v ap bp d de Ω pert).smul d.le
    rw [hurwitz_orbit_row_difference ap bp d r f hf a scope u]
    apply row.mono d.le
    rw [mul_comm δ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right ..) count) d.le

end YoungWu
end

-- OrbitGainSmooth
section
open Real Set Filter
open scoped ContDiff ComplexConjugate Topology
namespace YoungWu

noncomputable def hurwitzOrbitMellinPacket (b s c : Bool) (w : ℝ × HurwitzOrbitPlane) : ℂ :=
  let q := hurwitzNormalizedSignedProfile s (Real.exp w.1 * w.2.1 * hurwitzOrbitOrdinate b w.2)
  (hurwitzOrbitWindowPair b w.2 : ℂ) * (if c then conj q else q)

theorem hurwitz_orbit_packet_smooth (b s c : Bool) :
    ContDiff ℝ ∞ (hurwitzOrbitMellinPacket b s c) := by
  let Q := fun w : ℝ × HurwitzOrbitPlane => Real.exp w.1 * w.2.1 * hurwitzOrbitOrdinate b w.2
  have q : ContDiff ℝ ∞ Q := by
    cases b <;> simp only [Q,hurwitzOrbitOrdinate,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  have wc : ContDiff ℝ ∞ (fun w : ℝ × HurwitzOrbitPlane => (hurwitzOrbitWindowPair b w.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((hurwitz_orbit_pair_smooth b).comp contDiff_snd)
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hit : 0 < Q w
  · have d := (hurwitz_orbit_signed_smooth s hit).comp w q.contDiffAt
    cases c
    · exact wc.contDiffAt.mul d
    · exact wc.contDiffAt.mul (Complex.conjCLE.contDiff.contDiffAt.comp w d)
  · have shape : w.2.1 < 9/8 ∨ hurwitzOrbitOrdinate b w.2 < 9/16 := by
      by_contra! hn
      exact hit (mul_pos (mul_pos (Real.exp_pos _) (by linarith [hn.1])) (by linarith [hn.2]))
    have nh : ∀ᶠ u : ℝ × HurwitzOrbitPlane in 𝓝 w, hurwitzOrbitWindowPair b u.2 = 0 := by
      rcases shape with h|h
      · have v : Continuous (fun u : ℝ × HurwitzOrbitPlane => u.2.1) := by fun_prop
        filter_upwards [v.continuousAt.eventually (eventually_lt_nhds h)] with u hu
        by_contra nz
        exact lt_asymm hu (hurwitz_orbit_pair_support b u.2 nz).1
      · have v : Continuous (fun u : ℝ × HurwitzOrbitPlane => hurwitzOrbitOrdinate b u.2) := by
          cases b <;> simp only [hurwitzOrbitOrdinate,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
        filter_upwards [v.continuousAt.eventually (eventually_lt_nhds h)] with u hu
        by_contra nz
        exact lt_asymm hu (hurwitz_orbit_pair_support b u.2 nz).2.2.1
    apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
    filter_upwards [nh] with u hu
    simp [hurwitzOrbitMellinPacket,hu]

noncomputable def hurwitzOrbitPacket (A B : ℝ) (b s c : Bool) : HurwitzOrbitPlane → ℂ :=
  hurwitzOrbitScaledTest A B (fun z => hurwitzOrbitMellinPacket b s c (Real.log (A*B),z))

theorem hurwitz_orbit_packet_measurable (A B : ℝ) (b s c : Bool) :
    Measurable (hurwitzOrbitPacket A B b s c) := by
  apply (hurwitz_orbit_packet_smooth b s c).continuous.measurable.comp
    (show Measurable (fun z => (Real.log (A*B),hurwitzOrbitCoordinates A B z)) by
      unfold hurwitzOrbitCoordinates; fun_prop)

end YoungWu
end

-- RatioPhysicalDerivative
section
open Complex Real Set MeasureTheory Filter
namespace YoungWu

noncomputable def hurwitzChordRadialPair (d s t:Bool) (y a R:ℝ) : ℂ :=
  hurwitzNormalizedSignedProfile s (y*(a/R))*hurwitzNormalizedSignedProfile t (y*(hurwitzChordPartnerUnit d a*R))/(R:ℂ)

noncomputable def hurwitzChordRadialDerivative (d s t:Bool) (y a R:ℝ) : ℂ :=
  let X:=y*(a/R)
  let Z:=y*(hurwitzChordPartnerUnit d a*R)
  let F:=hurwitzNormalizedSignedProfile s
  let G:=hurwitzNormalizedSignedProfile t
  (F X*G Z+((X:ℂ)*deriv F X)*G Z+F X*((Z:ℂ)*deriv G Z))/(R:ℂ)

theorem hurwitz_ratio_physical_derivative (d s t:Bool) {y a R:ℝ}
    (yp:0<y) (ap:a∈hurwitzUnitChordDomain d) (rp:0<R) :
    HasDerivAt (fun y:ℝ=>(y:ℂ)*hurwitzChordRadialPair d s t y a R)
      (hurwitzChordRadialDerivative d s t y a R) y :=by
  obtain ⟨_,_,E⟩:=hurwitz_signed_profile_derivative (σ:=3/4) (by norm_num) (by norm_num)
  let f:=hurwitzNormalizedSignedProfile s
  let g:=hurwitzNormalizedSignedProfile t
  let u:=a/R
  let v:=hurwitzChordPartnerUnit d a*R
  have pos:=hurwitz_chord_partner_pos d ap
  have chain (F:ℝ→ℂ) (k:ℝ) (h:DifferentiableAt ℝ F (y*k)) :
      HasDerivAt (fun z:ℝ=>F (z*k)) ((k:ℂ)*deriv F (y*k)) y :=by
    have dr : HasDerivAt (fun z:ℝ=>z*k) k y:=by simpa only [one_mul] using (hasDerivAt_id' y).mul_const k
    simpa only [Function.comp_def,Complex.real_smul] using! h.hasDerivAt.scomp y dr
  have h:=(chain f u (E s (mul_pos yp (div_pos pos.1 rp))).1).fun_mul (chain g v (E t (mul_pos yp (mul_pos pos.2 rp))).1)
  have coef:HasDerivAt (fun z:ℝ=>(z:ℂ)) 1 y:=by simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one] using! (Complex.ofRealCLM.hasDerivAt (x:=y))
  apply (coef.fun_mul (h.div_const (R:ℂ))).congr_deriv
  dsimp only [hurwitzChordRadialDerivative,f,g,u,v]
  push_cast;ring

private theorem geometric_factor {σ τ y a b R:ℝ} (yp:0<y) (ap:0<a) (bp:0<b) (rp:0<R) (sum:σ+τ=3/2) :
    (y*(a/R))^(-σ)*(y*(b*R))^(-τ)/R=y^(-(3/2):ℝ)*(a^(-σ)*b^(-τ))*R^(σ-τ-1) :=by
  have yy:y^(-σ)*y^(-τ)=y^(-(3/2):ℝ):=by rw [←Real.rpow_add yp];congr 1;linarith
  have rr:R^σ*R^(-τ)/R=R^(σ-τ-1):=by rw [Real.rpow_sub rp (σ-τ) 1,Real.rpow_one,←Real.rpow_add rp,←sub_eq_add_neg]
  rw [Real.mul_rpow yp.le (div_nonneg ap.le rp.le),Real.div_rpow ap.le rp.le,
    Real.mul_rpow yp.le (mul_nonneg bp.le rp.le),Real.mul_rpow bp.le rp.le,Real.rpow_neg rp.le σ,
    ←yy,←rr]
  simp only [div_eq_mul_inv,inv_inv];ring

theorem hurwitz_ratio_physical_bounds :
    ∃ C:ℝ,0≤C ∧ ∀(d s t:Bool) {y a R:ℝ},0<y→a∈hurwitzUnitChordDomain d→0<R→
      let U:=C*(y^(-(3/2):ℝ)*(hurwitzChordEnvelope d a*hurwitzRatioDecay R))
      ‖hurwitzChordRadialPair d s t y a R‖≤U ∧ ‖hurwitzChordRadialDerivative d s t y a R‖≤U :=by
  obtain ⟨A,a0,E⟩:=hurwitz_signed_profile_derivative (σ:=5/8) (by norm_num) (by norm_num)
  obtain ⟨B,b0,H⟩:=hurwitz_signed_profile_derivative (σ:=7/8) (by norm_num) (by norm_num)
  let C:=max A B
  have c0:0≤C:=a0.trans (le_max_left ..)
  refine ⟨3*C*C,by positivity,fun d s t {y a R} yp ha rp=>?_⟩
  let b:=hurwitzChordPartnerUnit d a
  let X:=y*(a/R)
  let Z:=y*(b*R)
  have ap:=hurwitz_chord_partner_pos d ha
  have xp:0<X:=mul_pos yp (div_pos ap.1 rp)
  have zp:0<Z:=mul_pos yp (mul_pos ap.2 rp)
  let f:=hurwitzNormalizedSignedProfile s
  let g:=hurwitzNormalizedSignedProfile t
  have h (j:Bool) (x:ℝ) (hx:0<x) (σ:ℝ) (one:σ=5/8 ∨ σ=7/8) :
      ‖hurwitzNormalizedSignedProfile j x‖≤C*x^(-σ) ∧ ‖(x:ℂ)*deriv (hurwitzNormalizedSignedProfile j) x‖≤C*x^(-σ) :=by
    rcases one with rfl|rfl
    · have M:=mul_le_mul_of_nonneg_right (le_max_left A B) (Real.rpow_nonneg hx.le (-(5/8):ℝ))
      exact ⟨(E j hx).2.1.trans M,(E j hx).2.2.trans M⟩
    · have M:=mul_le_mul_of_nonneg_right (le_max_right A B) (Real.rpow_nonneg hx.le (-(7/8):ℝ))
      exact ⟨(H j hx).2.1.trans M,(H j hx).2.2.trans M⟩
  have step (σ τ:ℝ) (hs:σ=5/8 ∨ σ=7/8) (ht:τ=5/8 ∨ τ=7/8) (sum:σ+τ=3/2)
      (r:R^(σ-τ-1)=hurwitzRatioDecay R) :
      let U:=3*C*C*(y^(-(3/2):ℝ)*(hurwitzChordEnvelope d a*hurwitzRatioDecay R))
      ‖hurwitzChordRadialPair d s t y a R‖≤U ∧ ‖hurwitzChordRadialDerivative d s t y a R‖≤U :=by
    intro U
    let P:=C*X^(-σ)*(C*Z^(-τ))
    have pp:0≤P:=by dsimp only [P];positivity
    have hh:=h s X xp σ hs
    have gg:=h t Z zp τ ht
    have m1:‖f X*g Z‖≤P:=by rw [norm_mul];exact mul_le_mul hh.1 gg.1 (norm_nonneg _) (by positivity)
    have m2:‖((X:ℂ)*deriv f X)*g Z‖≤P:=by rw [norm_mul];exact mul_le_mul hh.2 gg.1 (norm_nonneg _) (by positivity)
    have m3:‖f X*((Z:ℂ)*deriv g Z)‖≤P:=by rw [norm_mul];exact mul_le_mul hh.1 gg.2 (norm_nonneg _) (by positivity)
    have mb:‖f X*g Z+((X:ℂ)*deriv f X)*g Z+f X*((Z:ℂ)*deriv g Z)‖≤3*P:=by
      exact (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans (add_le_add m1 m2)) m3).trans_eq (by ring))
    have ch:=hurwitz_chord_mixed_bound d ha (σ:=σ) (τ:=τ) (by rcases hs with rfl|rfl <;> norm_num) (by rcases ht with rfl|rfl <;> norm_num)
      (by rcases hs with rfl|rfl <;> norm_num) (by rcases ht with rfl|rfl <;> norm_num) sum
    have final : 3*P/R≤U:=by
      calc
        _=3*C*C*(X^(-σ)*Z^(-τ)/R):=by dsimp only [P];ring
        _=3*C*C*(y^(-(3/2):ℝ)*(a^(-σ)*b^(-τ))*R^(σ-τ-1)) :=by rw [geometric_factor yp ap.1 ap.2 rp sum]
        _≤_:=by dsimp only [U];rw [←r,mul_assoc (y^(-(3/2):ℝ))];gcongr
    constructor
    · change ‖f X*g Z/(R:ℂ)‖≤U;rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
      exact (div_le_div_of_nonneg_right (m1.trans (by linarith)) rp.le).trans final
    · change ‖(f X*g Z+((X:ℂ)*deriv f X)*g Z+f X*((Z:ℂ)*deriv g Z))/(R:ℂ)‖≤U
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
      exact (div_le_div_of_nonneg_right mb rp.le).trans final
  by_cases small:R≤1
  · exact step (7/8) (5/8) (Or.inr rfl) (Or.inl rfl) (by norm_num) (by simp [hurwitzRatioDecay,small];norm_num)
  · exact step (5/8) (7/8) (Or.inl rfl) (Or.inr rfl) (by norm_num) (by simp [hurwitzRatioDecay,small];norm_num)

end YoungWu
end

-- RatioWindowKernel
section
open Complex Real MeasureTheory Set Filter
open scoped Topology
namespace YoungWu
open private chord_domain from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part030RadialMellinPair

noncomputable def hurwitzRatioMeasure (d:Bool) : Measure (ℝ×ℝ) :=
  (volume.restrict (hurwitzUnitChordDomain d)).prod (volume.restrict (Ioi (0:ℝ)))

noncomputable def hurwitzRatioEnvelope (d:Bool) (v:ℝ×ℝ) :=hurwitzChordEnvelope d v.1*hurwitzRatioDecay v.2

theorem hurwitz_ratio_measure_ae (d:Bool) :
    ∀ᵐ v ∂hurwitzRatioMeasure d,v.1∈hurwitzUnitChordDomain d ∧ 0<v.2 :=by
  unfold hurwitzRatioMeasure;rw [Measure.prod_restrict]
  exact ae_restrict_mem ((chord_domain d).prod measurableSet_Ioi)

theorem hurwitz_ratio_envelope_integrable (d:Bool) : Integrable (hurwitzRatioEnvelope d) (hurwitzRatioMeasure d) :=
  (hurwitz_chord_envelope_integrable d).mul_prod hurwitz_ratio_decay_integrable

theorem hurwitz_ratio_envelope_nonneg (d:Bool) {v:ℝ×ℝ} (h:v.1∈hurwitzUnitChordDomain d) (r:0<v.2) :
    0≤hurwitzRatioEnvelope d v :=by
  have h1:0≤hurwitzChordEnvelope d v.1:=by
    cases d
    · simp only [hurwitzUnitChordDomain,hurwitzChordEnvelope,Bool.false_eq_true,ite_false] at h ⊢
      exact Real.rpow_nonneg (mul_nonneg h.1.le (sub_nonneg.mpr h.2.le)) _
    · simp only [hurwitzUnitChordDomain,hurwitzChordEnvelope,ite_true,mem_Ioi] at h ⊢
      split <;> exact Real.rpow_nonneg h.le _
  have h2:0≤hurwitzRatioDecay v.2:=by unfold hurwitzRatioDecay;split <;> exact Real.rpow_nonneg r.le _
  exact mul_nonneg h1 h2

theorem hurwitz_ratio_kernels_measurable (d s t:Bool) :
    Measurable (fun v:ℝ×(ℝ×ℝ)=>hurwitzChordRadialPair d s t v.1 v.2.1 v.2.2) ∧
    Measurable (fun v:ℝ×(ℝ×ℝ)=>hurwitzChordRadialDerivative d s t v.1 v.2.1 v.2.2) :=by
  let X (v:ℝ×(ℝ×ℝ)):=v.1*(v.2.1/v.2.2)
  let Z (v:ℝ×(ℝ×ℝ)):=v.1*(hurwitzChordPartnerUnit d v.2.1*v.2.2)
  have xm:Measurable X:=by dsimp [X];fun_prop
  have zm:Measurable Z:=by cases d <;> dsimp [Z,hurwitzChordPartnerUnit] <;> fun_prop
  have rm:Measurable (fun v:ℝ×(ℝ×ℝ)=>(v.2.2:ℂ)):=by fun_prop
  have f:=(hurwitz_signed_profile_measurable s).comp xm
  have g:=(hurwitz_signed_profile_measurable t).comp zm
  have df:=(measurable_deriv (hurwitzNormalizedSignedProfile s)).comp xm
  have dg:=(measurable_deriv (hurwitzNormalizedSignedProfile t)).comp zm
  exact ⟨(f.mul g).div rm,(((f.mul g).add (((Complex.measurable_ofReal.comp xm).mul df).mul g)).add
    (f.mul ((Complex.measurable_ofReal.comp zm).mul dg))).div rm⟩

theorem hurwitz_ratio_discrepancy_integrable (d s t:Bool) (χ:ℝ→ℂ) (hm:Measurable χ) (hb:∀R:ℝ,0<R→‖χ R‖≤1) :
    Integrable (fun v:ℝ×(ℝ×ℝ)=>(hurwitzTotientDiscrepancy v.1:ℂ)*(χ v.2.2*hurwitzChordRadialDerivative d s t v.1 v.2.1 v.2.2))
      ((volume.restrict (Ioi (0:ℝ))).prod (hurwitzRatioMeasure d)) :=by
  obtain ⟨C,c0,H⟩:=hurwitz_ratio_physical_bounds
  let ν:=volume.restrict (Ioi (0:ℝ))
  let μ:=hurwitzRatioMeasure d
  have dm:Measurable (fun v:ℝ×(ℝ×ℝ)=>(hurwitzTotientDiscrepancy v.1:ℂ)):=
    Complex.measurable_ofReal.comp (hurwitz_totient_discrepancy_measurable.comp measurable_fst)
  have m:=(dm.mul ((hm.comp (measurable_snd.comp measurable_snd)).mul (hurwitz_ratio_kernels_measurable d s t).2)).aestronglyMeasurable (μ:=ν.prod μ)
  have both:∀ᵐ v:ℝ×(ℝ×ℝ) ∂ν.prod μ,0<v.1 ∧ v.2.1∈hurwitzUnitChordDomain d ∧ 0<v.2.2:=by
    dsimp only [μ,ν,hurwitzRatioMeasure];rw [Measure.prod_restrict,Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioi.prod ((chord_domain d).prod measurableSet_Ioi))
  apply ((hurwitz_ratio_majorant_integrable d).const_mul C).mono' m ?_
  filter_upwards [both] with v hh
  obtain ⟨yp,hp⟩:=hh
  obtain ⟨y,a,R⟩:=v
  change 0<y at yp;change a∈hurwitzUnitChordDomain d ∧ 0<R at hp
  change ‖(hurwitzTotientDiscrepancy y:ℂ)*(χ R*hurwitzChordRadialDerivative d s t y a R)‖≤_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have lim:=(mul_le_of_le_one_left (norm_nonneg _) (hb R hp.2)).trans (H d s t yp hp.1 hp.2).2
  exact (mul_le_mul_of_nonneg_left lim (abs_nonneg _)).trans_eq (by ring)

end YoungWu
end

-- AspectDensity
section
open Complex Real MeasureTheory Set Filter
open scoped Topology
namespace YoungWu
open private chord_domain from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part030RadialMellinPair

set_option maxHeartbeats 1000000 in
noncomputable def hurwitzAspectDensity (d s t:Bool) (R:ℝ) : ℂ :=
  -(∫y in Ioi (0:ℝ),(hurwitzTotientDiscrepancy y:ℂ)*deriv (hurwitzAspectSlice d s t R) y)

set_option maxHeartbeats 450000 in
theorem hurwitz_aspect_slice_derivative (d s t:Bool) {R:ℝ} (rp:0<R) :
    ∃B:ℝ,0≤B ∧ ∀{y:ℝ},0<y→
      HasDerivAt (hurwitzAspectSlice d s t R)
        ((R:ℂ)*∫a in hurwitzUnitChordDomain d,hurwitzChordRadialDerivative d s t y a R) y ∧
      ‖hurwitzAspectSlice d s t R y‖≤B*y^(-(1/2):ℝ) ∧
      ‖(y:ℂ)*deriv (hurwitzAspectSlice d s t R) y‖≤B*y^(-(1/2):ℝ) :=by
  let μ:=volume.restrict (hurwitzUnitChordDomain d)
  let P (y a:ℝ):=(R:ℂ)*hurwitzChordRadialPair d s t y a R
  let Q (y a:ℝ):=(R:ℂ)*hurwitzChordRadialDerivative d s t y a R
  obtain ⟨C,c0,H⟩:=hurwitz_ratio_physical_bounds
  let E (a:ℝ):=(R*C*hurwitzRatioDecay R)*hurwitzChordEnvelope d a
  have ae:∀ᵐ a ∂μ,a∈hurwitzUnitChordDomain d:=ae_restrict_mem (chord_domain d)
  have rn:(R:ℂ)≠0:=Complex.ofReal_ne_zero.mpr rp.ne'
  have re {a:ℝ} (ha:a∈hurwitzUnitChordDomain d):0≤E a:=by
    have h:=hurwitz_ratio_envelope_nonneg d (v:=(a,R)) ha rp
    change 0≤hurwitzChordEnvelope d a*hurwitzRatioDecay R at h
    dsimp only [E];nlinarith only [mul_nonneg (mul_nonneg rp.le c0) h]
  have ei:Integrable E μ:=(hurwitz_chord_envelope_integrable d).const_mul _
  have eq (y:ℝ) : hurwitzAspectSlice d s t R y=∫a,(y:ℂ)*P y a ∂μ :=by
    unfold hurwitzAspectSlice
    rw [MeasureTheory.integral_const_mul]
    apply congrArg (fun v:ℂ=>(y:ℂ)*v)
    apply setIntegral_congr_fun (chord_domain d);intro a _
    dsimp only [P]
    unfold hurwitzChordRadialPair hurwitzChordPartnerUnit
    have sc (z:ℂ):(R:ℂ)*(z/(R:ℂ))=z:=by field_simp
    rw [sc];simp only [mul_div_assoc,mul_assoc]
  have m:=hurwitz_ratio_kernels_measurable d s t
  have cm (w:ℝ):Measurable (fun a:ℝ=>(w,(a,R))):=measurable_const.prodMk (measurable_id.prodMk measurable_const)
  have pM (w:ℝ):Measurable (P w):=by
    have h:=m.1.comp (cm w)
    have j:Measurable (fun _a:ℝ=>(R:ℂ)):=measurable_const
    exact j.mul h
  have qM (w:ℝ):Measurable (Q w):=by
    have h:=m.2.comp (cm w)
    have j:Measurable (fun _a:ℝ=>(R:ℂ)):=measurable_const
    exact j.mul h
  have bound:∀ᵐ a ∂μ,∀w:ℝ,0<w→‖P w a‖≤w^(-(3/2):ℝ)*E a ∧ ‖Q w a‖≤w^(-(3/2):ℝ)*E a:=by
    filter_upwards [ae] with a ha;intro w wp
    have h:=H d s t wp ha rp
    have conv:R*(C*(w^(-(3/2):ℝ)*(hurwitzChordEnvelope d a*hurwitzRatioDecay R)))=w^(-(3/2):ℝ)*E a:=by dsimp only [E];ring
    dsimp only [P,Q];simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
    exact ⟨(mul_le_mul_of_nonneg_left h.1 rp.le).trans_eq conv,(mul_le_mul_of_nonneg_left h.2 rp.le).trans_eq conv⟩
  have dr:∀ᵐ a ∂μ,∀w:ℝ,0<w→HasDerivAt (fun y:ℝ=>(y:ℂ)*P y a) (Q w a) w:=by
    filter_upwards [ae] with a ha;intro w wp
    have e:= (hurwitz_ratio_physical_derivative d s t wp ha rp).const_mul (R:ℂ)
    exact e.congr_of_eventuallyEq (.of_forall (fun y=>by dsimp only [P];ring))
  refine ⟨∫a,E a ∂μ,integral_nonneg_of_ae (ae.mono (fun _ ha=>re ha)),fun {y} yp=>?_⟩
  have h:=hurwitz_integrate_layer μ P Q E ei (ae.mono (fun _ ha=>re ha)) pM qM bound dr yp
  have eqf:=funext eq
  have line:(∫a,Q y a ∂μ)=(R:ℂ)*∫a in hurwitzUnitChordDomain d,hurwitzChordRadialDerivative d s t y a R:=by dsimp only [Q,μ];rw [MeasureTheory.integral_const_mul]
  rw [←line,eqf]
  exact ⟨h.1,h.2.2.2⟩

set_option maxHeartbeats 1000000 in
theorem hurwitz_aspect_density_limit (d s t:Bool) {R:ℝ} (rp:0<R) :
    IntegrableOn (fun y:ℝ=>(hurwitzTotientDiscrepancy y:ℂ)*deriv (hurwitzAspectSlice d s t R) y) (Ioi 0) ∧
    Tendsto (hurwitzCenteredLayerPrefix (hurwitzAspectSlice d s t R)) atTop (𝓝 (hurwitzAspectDensity d s t R)) :=by
  obtain ⟨B,b0,H⟩:=hurwitz_aspect_slice_derivative d s t rp
  exact hurwitz_geometric_layer_limit _ b0 (fun hp=>(H hp).1.differentiableAt) (fun _ hp=>(H hp).2)

end YoungWu
end

-- IntegerDensity
section
open Real MeasureTheory Filter Finset Set
open scoped Topology ComplexConjugate
namespace YoungWu

noncomputable def hurwitzSignedAspectDensity (s w z:Bool) (R:ℝ) : ℂ :=
  if s then hurwitzAspectDensity false w z R else
    hurwitzAspectDensity true w z R+hurwitzAspectDensity true z w R⁻¹

private theorem pair_int_sum (f:ℤ→ℂ) (f0:f 0=0) (N:ℕ) :
    ∑m∈Finset.Icc (-(N:ℤ)) N,f m=∑n∈Finset.Icc 1 N,(f (-(n:ℤ))+f n):=by
  induction N with
  | zero=>simp [f0]
  | succ n ih=>
    have split:Finset.Icc (-((n+1:ℕ):ℤ)) ((n+1:ℕ):ℤ)=insert (-((n+1:ℕ):ℤ)) (insert ((n+1:ℕ):ℤ) (Finset.Icc (-(n:ℤ)) n)):=by
      ext m;simp only [Finset.mem_Icc,Finset.mem_insert,Nat.cast_add,Nat.cast_one];omega
    rw [split,sum_insert (by simp;omega),sum_insert (by simp),ih,sum_Icc_succ_top (by omega : 1≤n+1)]
    abel

private theorem slice_compact (d w z:Bool) {R:ℝ} (rp:0<R) (N:ℕ) :
    IntegrableOn (hurwitzAspectSlice d w z R) (Ioc 0 (N:ℝ)) := by
  obtain ⟨B,_,H⟩:=hurwitz_aspect_slice_derivative d w z rp
  have i:IntervalIntegrable (fun y:ℝ=>y^(-(1/2):ℝ)) volume 0 (N:ℝ):=intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  apply (((intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg N)).mp i).const_mul B).mono'
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioc
    exact fun y hy=>(H hy.1).1.continuousAt.continuousWithinAt
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with y hy
    exact (H hy.1).2.1

theorem hurwitz_integer_density {R:ℝ} (rp:0<R) (s w z:Bool) :
    let Z:ℂ:=((6/π^2:ℝ):ℂ)
    (∑'m:ℤ,hurwitzAspectIntegerTerm s w z m R)-
      Z^2*((∫x in Ioi (0:ℝ),hurwitzNormalizedSignedProfile w x)*(∫x in Ioi (0:ℝ),hurwitzNormalizedSignedProfile z x))=
      Z*hurwitzSignedAspectDensity s w z R := by
  intro Z
  let f (m:ℤ):=hurwitzAspectIntegerTerm s w z m R
  let S:=hurwitzSignedAspectSlice s w z R
  have f0:f 0=0:=by simp [f,hurwitzAspectIntegerTerm,hurwitzMeanDeterminant]
  have pos (n:ℕ) (np:0<n):
      f (-(n:ℤ))+f n=Z*(S n*((n.totient:ℂ)/n)):=by
    have b:=hurwitz_cross_chord_branches rp (Nat.cast_pos.mpr np) w z
    dsimp only at b
    dsimp only [f,hurwitzAspectIntegerTerm]
    simp only [Int.natAbs_neg,Int.natAbs_natCast,Int.cast_neg,Int.cast_natCast]
    cases s
    · rw [b.2.2.1,b.2.2.2];dsimp only [S,hurwitzSignedAspectSlice,hurwitzMeanDeterminant,Z];simp only [Bool.false_eq_true,ite_false,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast];ring
    · rw [b.1,b.2.1];dsimp only [S,hurwitzSignedAspectSlice,hurwitzMeanDeterminant,Z];simp only [ite_true,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast];ring
  have geom:Tendsto (hurwitzCenteredLayerPrefix S) atTop (𝓝 (hurwitzSignedAspectDensity s w z R)):=by
    cases s
    · apply ((hurwitz_aspect_density_limit true w z rp).2.add (hurwitz_aspect_density_limit true z w (inv_pos.mpr rp)).2).congr
      intro n;unfold hurwitzCenteredLayerPrefix
      simp only [S,hurwitzSignedAspectSlice,Bool.false_eq_true,ite_false,add_mul,sum_add_distrib,integral_add (slice_compact _ _ _ rp _) (slice_compact _ _ _ (inv_pos.mpr rp) _)]
      ring
    · exact (hurwitz_aspect_density_limit false w z rp).2
  have pair:=((hurwitz_aspect_integer_summable rp s w z).hasSum.comp (Finset.tendsto_Icc_neg (R:=ℤ)))
  have main:Tendsto (fun n:ℕ=>∑m∈Finset.Icc (-(n:ℤ)) n,f m) atTop (𝓝 (∑'m:ℤ,f m)):=pair
  have bg:=hurwitz_slice_background rp s w z
  have back:=intervalIntegral_tendsto_integral_Ioi 0 bg.1 (tendsto_natCast_atTop_atTop (R:=ℝ))
  simp_rw [intervalIntegral.integral_of_le (Nat.cast_nonneg _)] at back
  rw [bg.2] at back
  apply tendsto_nhds_unique (main.sub (back.const_mul (Z^2)))
  apply (geom.const_mul Z).congr
  intro n
  dsimp only [hurwitzCenteredLayerPrefix]
  rw [pair_int_sum f f0,mul_sub,mul_sum]
  congr 1
  · exact sum_congr rfl fun v hv=>(pos v (Finset.mem_Icc.mp hv).1).symm
  · dsimp only [Z,S];ring

end YoungWu
end

-- CenteredHaarCell
section
open Real MeasureTheory Set Filter
open scoped Topology ComplexConjugate
namespace YoungWu

theorem hurwitz_cell_const_mul (q:ℝ) (Z:ℂ) (F:ℝ→ℂ) :
    hurwitzHaarAspectCell q (fun R=>Z*F R)=Z*hurwitzHaarAspectCell q F := by
  unfold hurwitzHaarAspectCell
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr;intro u _
  dsimp only;rw [←intervalIntegral.integral_smul,←intervalIntegral.integral_smul,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr;intro v _
  dsimp only;simp only [Complex.real_smul];ring

theorem hurwitz_cell_const (q:ℝ) (b:ℂ) :
    hurwitzHaarAspectCell q (fun _=>b)=(log 2:ℝ) • ((log 2:ℝ) • b) := by
  unfold hurwitzHaarAspectCell
  have e : (∫x in (1:ℝ)..2,x⁻¹)=log 2:=by simpa only [div_one] using integral_inv (a:=(1:ℝ)) (b:=2) (by norm_num [Set.uIcc_of_le])
  rw [intervalIntegral.integral_smul_const,intervalIntegral.integral_smul_const,e]

theorem hurwitz_profile_integral_real (w:Bool) :
    conj (∫x in Ioi (0:ℝ),hurwitzNormalizedSignedProfile w x)=∫x in Ioi (0:ℝ),hurwitzNormalizedSignedProfile w x:=by
  rw [←integral_conj];exact setIntegral_congr_fun measurableSet_Ioi fun _ hx=>hurwitz_signed_profile_conj w hx

theorem hurwitz_own_infinite_cell {ρ:ℝ} (rp:0<ρ) (s w z:Bool) :
    hurwitzOwnInfiniteMain ρ s w z=((6/π^2:ℝ):ℂ)*hurwitzHaarAspectCell ρ⁻¹ (hurwitzSignedAspectDensity s w z) :=by
  let Z:ℂ:=((6/π^2:ℝ):ℂ)
  let F (R:ℝ):=∑'m:ℤ,hurwitzAspectIntegerTerm s w z m R
  let x:=∫r in Ioi (0:ℝ),hurwitzNormalizedSignedProfile w r
  let y:=∫r in Ioi (0:ℝ),hurwitzNormalizedSignedProfile z r
  let b:=Z^2*(x*y)
  have fm:Measurable F:=Measurable.tsum fun m=>hurwitz_aspect_integer_meas s w z m
  let c:=min (1/(2*ρ)) (ρ/2)
  obtain ⟨C,_,P⟩:=hurwitz_aspect_integer_bound (show 0<c from lt_min (by positivity) (by positivity))
  let B (m:ℤ):=C*(1/(m:ℝ)^2)
  have bs:Summable B:=(Real.summable_one_div_int_pow.mpr (by norm_num : 1<(2:ℕ))).mul_left C
  have bd(u:ℝ)(hu:u∈Icc (1:ℝ) 2)(v:ℝ)(hv:v∈Icc (1:ℝ) 2):‖F (ρ⁻¹*v/u)‖≤∑'m:ℤ,B m:=by
    have up:=zero_lt_one.trans_le hu.1;have vp:=zero_lt_one.trans_le hv.1
    have eq:ρ⁻¹*v/u=v/(ρ*u):=by ring
    have lo:c≤v/(ρ*u):=by apply (min_le_left ..).trans;rw [div_le_div_iff₀ (by positivity) (by positivity)];nlinarith only [mul_le_mul_of_nonneg_left hu.2 rp.le,mul_le_mul_of_nonneg_left hv.1 (by positivity : 0≤2*ρ)]
    have hi:c≤(v/(ρ*u))⁻¹:=by apply (min_le_right ..).trans;rw [inv_div,div_le_div_iff₀ (by norm_num) vp];nlinarith only [mul_le_mul_of_nonneg_left hu.1 (by positivity : 0≤2*ρ),mul_le_mul_of_nonneg_left hv.2 rp.le]
    rw [eq];have j:=hurwitz_aspect_integer_summable (div_pos vp (mul_pos rp up)) s w z
    exact (norm_tsum_le_tsum_norm j.norm).trans (j.norm.tsum_le_tsum (fun m=>P s w z m lo hi) bs)
  have cell:=hurwitz_haar_cell_sub_const fm bd b
  unfold hurwitzOwnInfiniteMain
  rw [hurwitz_integer_series_cell rp]
  have bg:Z^2*((log 2 • x)*conj (log 2 • y))=hurwitzHaarAspectCell ρ⁻¹ (fun _=>b):=by
    rw [hurwitz_cell_const];simp only [Complex.real_smul,map_mul,Complex.conj_ofReal,show conj y=y from hurwitz_profile_integral_real z];dsimp only [b];ring
  change hurwitzHaarAspectCell ρ⁻¹ F-Z^2*((log 2 • x)*conj (log 2 • y))=_
  rw [bg,←cell,←hurwitz_cell_const_mul]
  unfold hurwitzHaarAspectCell
  apply intervalIntegral.integral_congr;intro u hu
  apply congrArg (u⁻¹ • ·)
  apply intervalIntegral.integral_congr;intro v hv
  rw [Set.uIcc_of_le (by norm_num : (1:ℝ)≤2)] at hu hv
  exact congrArg (v⁻¹ • ·) (hurwitz_integer_density (div_pos (mul_pos (inv_pos.mpr rp) (zero_lt_one.trans_le hv.1)) (zero_lt_one.trans_le hu.1)) s w z)

end YoungWu
end

-- SignedAspectSwap
section
open Real MeasureTheory Filter Finset Set
open scoped Topology ComplexConjugate
namespace YoungWu

private theorem prefix_conj {f g:ℝ→ℂ} (v:∀ y:ℝ,0<y→conj (f y)=g y) (n:ℕ) :
    conj (hurwitzCenteredLayerPrefix f n)=hurwitzCenteredLayerPrefix g n:=by
  unfold hurwitzCenteredLayerPrefix
  rw [map_sub,map_sum,map_mul,Complex.conj_ofReal,←integral_conj]
  congr 1
  · apply sum_congr rfl;intro y hy
    rw [map_mul,v _ (Nat.cast_pos.mpr (Finset.mem_Icc.mp hy).1)]
    simp
  · exact congrArg (_*·) (setIntegral_congr_fun measurableSet_Ioc fun y hy=>v y hy.1)

private theorem slice_conj (d w z:Bool) {R y:ℝ} (rp:0<R) (yp:0<y) :
    conj (hurwitzAspectSlice d w z R y)=hurwitzAspectSlice d w z R y:=by
  unfold hurwitzAspectSlice;rw [map_mul,Complex.conj_ofReal,←integral_conj]
  apply congrArg (_*·)
  apply setIntegral_congr_fun (by cases d <;> first | exact measurableSet_Ioi | exact measurableSet_Ioo)
  intro a ha
  have ap:0<a:=by cases d <;> first | exact ha.1 | exact ha
  have bp:0<(if d then 1+a else 1-a):=by
    cases d
    · exact sub_pos.mpr (show a<1 from ha.2)
    · exact add_pos one_pos ap
  dsimp only
  rw [map_mul,hurwitz_signed_profile_conj _ (div_pos (mul_pos yp ap) rp),hurwitz_signed_profile_conj _ (mul_pos (mul_pos yp bp) rp)]

private theorem density_conj (d w z:Bool) {R:ℝ} (rp:0<R) :
    conj (hurwitzAspectDensity d w z R)=hurwitzAspectDensity d w z R:=by
  have h:=(hurwitz_aspect_density_limit d w z rp).2
  apply tendsto_nhds_unique ((Complex.continuous_conj.continuousAt.tendsto.comp h).congr (fun n=>prefix_conj (fun y hy=>slice_conj d w z rp hy) n)) h

private theorem sum_slice_swap (w z:Bool) {R y:ℝ} (_rp:0<R) :
    hurwitzAspectSlice false z w R y=hurwitzAspectSlice false w z R⁻¹ y:=by
  unfold hurwitzAspectSlice
  apply congrArg (_*·)
  let f (x:ℝ):=hurwitzNormalizedSignedProfile z (y*x/R)*hurwitzNormalizedSignedProfile w (y*(1-x)*R)
  change (∫x in Ioo (0:ℝ) 1,f x)=∫x in Ioo (0:ℝ) 1,_
  rw [←integral_Ioc_eq_integral_Ioo,←integral_Ioc_eq_integral_Ioo,
      ←intervalIntegral.integral_of_le zero_le_one,←intervalIntegral.integral_of_le zero_le_one]
  have inv: (∫x in (0:ℝ)..1,f (1-x))=∫x in (0:ℝ)..1,f x := by
    simpa only [sub_self,sub_zero] using intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=1) f 1
  rw [←inv]
  apply intervalIntegral.integral_congr;intro x _
  dsimp only [f];simp only [sub_sub_cancel,inv_inv,div_eq_mul_inv,ite_false,Bool.false_eq_true]
  ring_nf

private theorem sum_density_swap (w z:Bool) {R:ℝ} (rp:0<R) :
    conj (hurwitzAspectDensity false z w R)=hurwitzAspectDensity false w z R⁻¹ :=by
  have l:=(hurwitz_aspect_density_limit false z w rp).2
  have r:=(hurwitz_aspect_density_limit false w z (inv_pos.mpr rp)).2
  apply tendsto_nhds_unique ((Complex.continuous_conj.continuousAt.tendsto.comp l).congr _) r
  intro n;exact prefix_conj (fun y yp=>(slice_conj _ _ _ rp yp).trans (sum_slice_swap _ _ rp)) n

theorem hurwitz_signed_aspect_swap (s w z:Bool) {R:ℝ} (rp:0<R) :
    conj (hurwitzSignedAspectDensity s z w R)=hurwitzSignedAspectDensity s w z R⁻¹ :=by
  cases s
  · simp only [hurwitzSignedAspectDensity,Bool.false_eq_true,ite_false,inv_inv,map_add,density_conj _ _ _ rp,density_conj _ _ _ (inv_pos.mpr rp),add_comm]
  · exact sum_density_swap w z rp

theorem hurwitz_haar_cell_conj {q:ℝ} (qp:0<q) (s w z:Bool) :
    conj (hurwitzHaarAspectCell q (hurwitzSignedAspectDensity s z w))=
    hurwitzHaarAspectCell q (fun R=>hurwitzSignedAspectDensity s w z R⁻¹) :=by
  have h:(1:ℝ)≤2:=by norm_num
  unfold hurwitzHaarAspectCell
  simp_rw [intervalIntegral.integral_of_le h]
  rw [←integral_conj]
  apply setIntegral_congr_fun measurableSet_Ioc;intro u hu
  dsimp only;simp only [Complex.real_smul,map_mul,Complex.conj_ofReal]
  rw [←integral_conj];apply congrArg (_*·)
  apply setIntegral_congr_fun measurableSet_Ioc;intro v hv
  simp only [map_mul,Complex.conj_ofReal]
  rw [hurwitz_signed_aspect_swap _ _ _ (div_pos (mul_pos qp (zero_lt_one.trans hv.1)) (zero_lt_one.trans hu.1))]

end YoungWu
end

-- EndpointRadialRow
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu

noncomputable def hurwitzEndpointRow (p k l x X y Y : ℕ) (s : Bool) (W : ℕ→ℕ→ℂ) :=
  ∑h∈(Ioc x X).filter (fun h=>h.Coprime k),∑j∈(Ioc y Y).filter (fun j=>j.Coprime l),
    (hurwitzDistinctDensityKernel p k l s h j:ℂ)*W h j

theorem hurwitz_endpoint_row_bound {p k l x X y Y N : ℕ} [Fact p.Prime] (odd : p≠2)
    (kp : 0<k) (lp : 0<l) (ku : k<p) (lu : l<p) (xu : X<p) (cap : X*l+Y*k≤p*N)
    (s : Bool) (W : ℕ→ℕ→ℂ) {M : ℝ} (m0 : 0≤M) (test : ∀ h∈Ioc x X,∀ j∈Ioc y Y,‖W h j‖≤M) :
    ‖hurwitzEndpointRow p k l x X y Y s W‖≤
    (((hurwitzCompactLevels N).card:ℝ)*((N:ℝ)*X/k+2)+(X:ℝ)*Y/p)*M := by
  let A:=(Ioc x X).filter (fun h=>h.Coprime k)
  let B:=(Ioc y Y).filter (fun j=>j.Coprime l)
  let I (h j : ℕ):=hurwitzDistinctLinearWeight (R:=ℝ) p k l s (fun _ _=>1) h j
  have poz (h j : ℕ) : 0≤I h j := by dsimp only [I,hurwitzDistinctLinearWeight];split_ifs <;> norm_num
  have per (h j : ℕ) : ‖(hurwitzDistinctDensityKernel p k l s h j:ℂ)‖≤I h j+1/(p:ℝ) := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    change |I h j-1/(p:ℝ)|≤_
    simpa only [abs_of_nonneg (poz h j),abs_of_nonneg (by positivity : 0≤1/(p:ℝ))] using abs_sub (I h j) (1/(p:ℝ))
  have add := hurwitz_compact_levels_fiber (k:=k) odd lp lu (x:=x) (y:=y) xu cap s
  have hits : (∑h∈A,∑j∈B,I h j)≤((hurwitzCompactLevels N).card:ℝ)*((N:ℝ)*X/k+2) := by
    change (∑h∈(Ioc x X).filter _,∑j∈(Ioc y Y).filter _,hurwitzDistinctLinearWeight (R:=ℝ) p k l s (fun _ _=>1) h j)≤_
    rw [add]
    trans ∑ _n∈hurwitzCompactLevels N,((N:ℝ)*X/k+2)
    · apply sum_le_sum;intro n hn
      obtain ⟨nn,ni⟩:=mem_erase.mp hn
      have ns:=abs_le.mpr (mem_Icc.mp ni)
      have bound : (n.natAbs:ℝ)≤N:=by exact_mod_cast (show (n.natAbs:ℤ)≤N by simpa only [Int.natCast_natAbs] using ns)
      exact (hurwitz_endpoint_layer_packing Fact.out kp lp (Nat.not_dvd_of_pos_of_lt kp ku) (Nat.not_dvd_of_pos_of_lt lp lu) nn s x X y Y).trans
        (add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) le_rfl)
    · simp only [sum_const,nsmul_eq_mul,le_refl]
  have card {i j : ℕ} (g : ℕ→Prop) [DecidablePred g] : (((Ioc i j).filter g).card:ℝ)≤j := by
    exact_mod_cast (card_filter_le ..).trans ((Nat.card_Ioc i j).le.trans (Nat.sub_le ..))
  have ind : (∑ _h∈A,∑ _j∈B,1/(p:ℝ))≤(X:ℝ)*Y/p := by
    simp only [sum_const,nsmul_eq_mul]
    have d:=div_le_div_of_nonneg_right (mul_le_mul (card (i:=x) (j:=X) (fun h=>h.Coprime k))
      (card (i:=y) (j:=Y) (fun j=>j.Coprime l)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg (α:=ℝ) p)
    apply le_trans _ d;apply le_of_eq;dsimp only [A,B];ring
  unfold hurwitzEndpointRow
  apply (norm_sum_le ..).trans
  trans ∑h∈A,∑j∈B,(I h j+1/(p:ℝ))*M
  · apply sum_le_sum;intro h hh;apply (norm_sum_le ..).trans;apply sum_le_sum;intro j hj
    rw [norm_mul]
    exact mul_le_mul (per h j) (test h (mem_filter.mp hh).1 j (mem_filter.mp hj).1) (norm_nonneg _) (add_nonneg (poz h j) (by positivity))
  · simp_rw [←sum_mul]
    simp_rw [sum_add_distrib]
    exact mul_le_mul_of_nonneg_right (add_le_add hits ind) m0

theorem hurwitz_endpoint_radial_product {a : ℝ} (ap : 0<a) : ∃ M : ℝ,0≤M ∧
    ∀ {p k l h j : ℕ},0<p → a≤(h:ℝ)*k/p → a≤(j:ℝ)*l/p → ∀ w z : Bool,
    ‖hurwitzMellinAreaWeight p w (h*k)*conj (hurwitzMellinAreaWeight p z (j*l))‖≤M/(p:ℝ) := by
  obtain ⟨A,aa,F⟩:=hurwitz_signed_profile_lipschitz ap
  refine ⟨A^2,sq_nonneg _,?_⟩
  intro p k l h j pp hk jl w z
  have pr:=Nat.cast_pos (α:=ℝ).mpr pp
  have b {i j : ℕ} (hi : a≤(i:ℝ)*j/p) (s : Bool) : sqrt p*‖hurwitzMellinAreaWeight p s (i*j)‖≤A := by
    have q:=congrArg norm (hurwitz_signed_profile_exact p pp i j s)
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)] at q
    exact q.trans_le ((F s).1 _ hi)
  rw [norm_mul,Complex.norm_conj,le_div_iff₀ pr]
  have q:=mul_le_mul (b hk w) (b jl z) (mul_nonneg (sqrt_nonneg _) (norm_nonneg _)) aa
  calc _ = (sqrt p*‖hurwitzMellinAreaWeight p w (h*k)‖)*(sqrt p*‖hurwitzMellinAreaWeight p z (j*l)‖) := by
          linear_combination -(‖hurwitzMellinAreaWeight p w (h*k)‖*‖hurwitzMellinAreaWeight p z (j*l)‖)*(sq_sqrt pr.le)
       _ ≤ _ := q.trans_eq (by ring)

end YoungWu
end

-- ShortEndpointNorm
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu

noncomputable def hurwitzRadialShortRow (p k l x X y Y : ℕ) (s w z : Bool) :=
  hurwitzEndpointRow p k l x X y Y s (fun h j=>hurwitzMellinAreaWeight p w (h*k)*conj (hurwitzMellinAreaWeight p z (j*l)))

theorem hurwitz_short_endpoint_norm (N : ℕ) {a B : ℝ} (ap : 0<a) (bp : 0≤B) :
    ∃ C : ℝ,0≤C ∧ ∀ {p K L k l x X y Y : ℕ} [Fact p.Prime],p≠2 → 0<K → 0<L →
      K≤k → k≤2*K → L≤l → l≤2*L → 2*K<p → 2*L<p → X<p → X*(2*L)+Y*(2*K)≤p*N →
      K*L≤p → a≤(x:ℝ)*K/p → a≤(y:ℝ)*L/p → (X:ℝ)*L/p≤B → (Y:ℝ)*K/p≤B →
      ∀ s w z : Bool,‖hurwitzRadialShortRow p k l x X y Y s w z‖≤C/((K:ℝ)*L) := by
  obtain ⟨M,m0,F⟩:=hurwitz_endpoint_radial_product ap
  let T:=((hurwitzCompactLevels N).card:ℝ)
  refine ⟨(T*((N:ℝ)*B+2)+B^2)*M,by dsimp only [T];positivity,?_⟩
  intro p K L k l x X y Y _ odd kp lp kk ku ll lu KP LP XP cap prod ax ay xb yb s w z
  have pp:=(Fact.out:p.Prime).pos
  have pr:=Nat.cast_pos (α:=ℝ).mpr pp
  have kr:=Nat.cast_pos (α:=ℝ).mpr kp
  have lr:=Nat.cast_pos (α:=ℝ).mpr lp
  have kz:=Nat.cast_pos (α:=ℝ).mpr (kp.trans_le kk)
  have P:=mul_pos kr lr
  have lo {x k K h : ℕ} (inK : K≤k) (hit : h∈Ioc x X) (base : a≤(x:ℝ)*K/p) : a≤(h:ℝ)*k/p :=
    base.trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul (mem_Ioc.mp hit).1.le inK) pr.le)
  have row:=hurwitz_endpoint_row_bound (k:=k) (l:=l) (x:=x) (y:=y) odd (kp.trans_le kk) (lp.trans_le ll)
    (ku.trans_lt KP) (lu.trans_lt LP) XP
    ((Nat.add_le_add (Nat.mul_le_mul_left X lu) (Nat.mul_le_mul_left Y ku)).trans cap) s
    (fun h j=>hurwitzMellinAreaWeight p w (h*k)*conj (hurwitzMellinAreaWeight p z (j*l)))
    (div_nonneg m0 pr.le) (fun h hh j hj=>F pp (lo kk hh ax) (ay.trans (div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.mul_le_mul (mem_Ioc.mp hj).1.le ll) pr.le)) w z)
  have kK : (K:ℝ)/k≤1:=(div_le_one kz).mpr (Nat.cast_le.mpr kk)
  have v : (X:ℝ)/k/p*((K:ℝ)*L)≤B := by
    calc _=((X:ℝ)*L/p)*((K:ℝ)/k) := by ring
         _≤B*1 := mul_le_mul xb kK (by positivity) bp
         _=_ := mul_one _
  have q : ((K:ℝ)*L)/p≤1:=(div_le_one pr).mpr (by exact_mod_cast prod)
  have r : (X:ℝ)*Y/p^2*((K:ℝ)*L)≤B^2 := by
    calc _=((X:ℝ)*L/p)*((Y:ℝ)*K/p) := by ring
         _≤B*B := mul_le_mul xb yb (by positivity) bp
         _=_ := by ring
  have g : ((N:ℝ)*X/k+2)/p*((K:ℝ)*L)≤(N:ℝ)*B+2 := by
    calc _=(N:ℝ)*((X:ℝ)/k/p*((K:ℝ)*L))+2*(((K:ℝ)*L)/p) := by ring
         _≤(N:ℝ)*B+2*1 := add_le_add (mul_le_mul_of_nonneg_left v (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_left q (by norm_num))
         _=_ := by ring
  apply row.trans
  apply (le_div_iff₀ P).mpr
  have h:=mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℝ) (hurwitzCompactLevels N).card)) r) m0
  dsimp only [T]
  convert h using 1; ring

end YoungWu
end

-- HalfOpenShortTransfer
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu

private theorem endpoint_difference {a b : ℕ} (ab : a<b) (f : ℕ→ℂ) :
    (∑ i∈Ico a b,f i)-∑ i∈Ioc a b,f i=f a-f b := by
  have e1 : insert a (Ioc a b)=Icc a b:=by ext j;simp only [mem_insert,mem_Ioc,mem_Icc];omega
  have e2 : insert b (Ico a b)=Icc a b:=by ext j;simp only [mem_insert,mem_Ico,mem_Icc];omega
  have eq:=congrArg (fun S:Finset ℕ=>∑i∈S,f i) (e1.trans e2.symm)
  simp only [sum_insert (by simp : a∉Ioc a b),sum_insert (by simp : b∉Ico a b)] at eq
  linear_combination -eq

theorem hurwitz_dyadic_half_open_difference {K L : ℕ} (kp : 0<K) (lp : 0<L) (f : ℕ→ℕ→ℂ) {M : ℝ}
    (bound : ∀ k∈Icc K (2*K),∀ l∈Icc L (2*L),‖f k l‖≤M) :
    ‖(∑k∈Ico K (2*K),∑l∈Ico L (2*L),f k l)-(∑k∈Ioc K (2*K),∑l∈Ioc L (2*L),f k l)‖≤2*((K:ℝ)+L)*M := by
  have kk : K<2*K:=by omega
  have ll : L<2*L:=by omega
  let a:=∑k∈Ico K (2*K),∑l∈Ico L (2*L),f k l
  let b:=∑k∈Ioc K (2*K),∑l∈Ico L (2*L),f k l
  let c:=∑k∈Ioc K (2*K),∑l∈Ioc L (2*L),f k l
  have x : a-b=∑l∈Ico L (2*L),(f K l-f (2*K) l) := by
    dsimp only [a,b];rw [endpoint_difference kk,sum_sub_distrib]
  have y : b-c=∑k∈Ioc K (2*K),(f k L-f k (2*L)) := by
    dsimp only [b,c];rw [←sum_sub_distrib]
    exact sum_congr rfl (fun k _=>endpoint_difference ll _)
  have J {S : Finset ℕ} (w : ℕ→ℂ) (v : ∀ i∈S,‖w i‖≤2*M) :
      ‖∑i∈S,w i‖≤(S.card:ℝ)*(2*M) := (norm_sum_le ..).trans ((sum_le_sum v).trans_eq (by simp))
  have fe (k j l n : ℕ) (hk:k∈Icc K (2*K)) (hj:j∈Icc K (2*K)) (hl:l∈Icc L (2*L)) (hn:n∈Icc L (2*L)) :
      ‖f k l-f j n‖≤2*M:=(norm_sub_le ..).trans ((add_le_add (bound k hk l hl) (bound j hj n hn)).trans_eq (by ring))
  change ‖a-c‖≤_
  rw [show a-c=(a-b)+(b-c) by abel,x,y]
  apply (norm_add_le ..).trans
  have q:=J (S:=Ico L (2*L)) (fun l=>f K l-f (2*K) l) (fun l hl=>fe _ _ _ _ (left_mem_Icc.mpr kk.le)
    (right_mem_Icc.mpr kk.le) (Ico_subset_Icc_self hl) (Ico_subset_Icc_self hl))
  have r:=J (S:=Ioc K (2*K)) (fun k=>f k L-f k (2*L)) (fun k hk=>fe _ _ _ _ (Ioc_subset_Icc_self hk)
    (Ioc_subset_Icc_self hk) (left_mem_Icc.mpr ll.le) (right_mem_Icc.mpr ll.le))
  apply (add_le_add q r).trans_eq
  rw [Nat.card_Ico,Nat.card_Ioc,show 2*L-L=L by omega,show 2*K-K=K by omega];ring

noncomputable def hurwitzLeftShortRadialBox (p K L x X y Y : ℕ) (s w z : Bool) :=
  ∑k∈Ico K (2*K),∑l∈Ico L (2*L),hurwitzRadialShortRow p k l x X y Y s w z

theorem hurwitz_physical_short_endpoint_transfer (N : ℕ) {a B : ℝ} (ap : 0<a) (bp : 0≤B) :
    ∃ C : ℝ,0≤C ∧ ∀ {p K L x X y Y : ℕ} [Fact p.Prime],p≠2 → 0<K → 0<L →
      2*K<p → 2*L<p → X<p → X*(2*L)+Y*(2*K)≤p*N → K*L≤p →
      a≤(x:ℝ)*K/p → a≤(y:ℝ)*L/p → (X:ℝ)*L/p≤B → (Y:ℝ)*K/p≤B →
      ∀ s w z : Bool,‖hurwitzLeftShortRadialBox p K L x X y Y s w z-hurwitzCenteredRadialBox p K L x X y Y s w z‖≤
        C*(1/(K:ℝ)+1/(L:ℝ)) := by
  obtain ⟨C,cp,F⟩:=hurwitz_short_endpoint_norm N ap bp
  refine ⟨2*C,by positivity,?_⟩
  intro p K L x X y Y _ odd kp lp KP LP XP cap prod ax ay xb yb s w z
  have h:=hurwitz_dyadic_half_open_difference kp lp (fun k l=>hurwitzRadialShortRow p k l x X y Y s w z) (fun k hk l hl=>
    F odd kp lp (mem_Icc.mp hk).1 (mem_Icc.mp hk).2 (mem_Icc.mp hl).1 (mem_Icc.mp hl).2 KP LP XP cap prod ax ay xb yb s w z)
  apply h.trans_eq
  have kr:=Nat.cast_pos (α:=ℝ).mpr kp;have lr:=Nat.cast_pos (α:=ℝ).mpr lp
  field_simp;ring

end YoungWu
end

-- PhysicalShortWindow
section
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu

noncomputable def hurwitzPhysicalShortWindow (p K x X : ℕ) :=
  (hurwitzForwardRays p).filter (fun v=>v.2∈Ico K (2*K) ∧ v.1∈Ioc x X)

private theorem valid_window {p K x X h k : ℕ} [Fact p.Prime] (kp : 0<K) (thin : 2*K≤x) (cap : X<p)
    (hk : k∈Ico K (2*K)) (hh : h∈Ioc x X) (co : h.Coprime k) : (h,k)∈hurwitzForwardRays p := by
  have sk:=kp.trans_le (mem_Ico.mp hk).1
  have kh:=((mem_Ico.mp hk).2.le.trans thin).trans_lt (mem_Ioc.mp hh).1
  have hp:=sk.trans kh
  have hq:=(mem_Ioc.mp hh).2.trans_lt cap
  have kq:=kh.trans hq
  have unit (n:ℕ) (sn:0<n) (sq:n<p) : (n:ZMod p)≠0:=fun e=>Nat.not_dvd_of_pos_of_lt sn sq ((ZMod.natCast_eq_zero_iff ..).mp e)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hurwitz_second_rays_iff.mpr ⟨hp,sk,co,by simpa only [pow_two] using Nat.mul_le_mul hq.le kq.le⟩,
    unit h hp hq,unit k sk kq⟩,kh⟩

theorem hurwitz_physical_short_window_sum {M : Type*} [AddCommMonoid M]
    {p K x X : ℕ} [Fact p.Prime] (kp : 0<K) (thin : 2*K≤x) (cap : X<p) (f : ℕ×ℕ→M) :
    (∑v∈hurwitzPhysicalShortWindow p K x X,f v)=
    ∑k∈Ico K (2*K),∑h∈(Ioc x X).filter (fun h=>h.Coprime k ∧ ¬p∣h),f (h,k) := by
  let A:=Ioc x X ×ˢ Ico K (2*K)
  have eq : hurwitzPhysicalShortWindow p K x X=A.filter (fun v=>v.1.Coprime v.2 ∧ ¬p∣v.1) := by
    ext v
    constructor
    · intro hv
      obtain ⟨m,k,h⟩:=mem_filter.mp hv
      obtain ⟨r,hu,_⟩:=mem_filter.mp (mem_filter.mp m).1
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h,k⟩,(hurwitz_second_ray_facts r).2.2.1,
        fun q=>hu ((ZMod.natCast_eq_zero_iff ..).mpr q)⟩
    · intro hv
      obtain ⟨r,c,_⟩:=mem_filter.mp hv
      obtain ⟨h,k⟩:=mem_product.mp r
      exact mem_filter.mpr ⟨valid_window kp thin cap k h c,k,h⟩
  rw [eq,sum_filter,sum_product,sum_comm]
  simp only [sum_filter]

theorem hurwitz_physical_short_window_box {p K L x X y Y : ℕ} [Fact p.Prime]
    (kp : 0<K) (lp : 0<L) (thin : 2*K≤x) (thin' : 2*L≤y) (cap : X<p) (cap' : Y<p) (s t : Bool) :
    hurwitzDistinctPhysicalDiscrepancy p (hurwitzPhysicalShortWindow p K x X ×ˢ hurwitzPhysicalShortWindow p L y Y) s t
      (hurwitzMellinSignedRayWeight p)=hurwitzLeftShortRadialBox p K L x X y Y (s.xor t) s t := by
  rw [hurwitzDistinctPhysicalDiscrepancy,sum_product,hurwitz_physical_short_window_sum kp thin cap]
  unfold hurwitzLeftShortRadialBox
  apply sum_congr rfl;intro k hk
  simp_rw [hurwitz_physical_short_window_sum lp thin' cap']
  rw [sum_comm];apply sum_congr rfl;intro l hl
  rw [hurwitz_masked_interval]
  unfold hurwitzDistinctPrimitiveBox hurwitzRadialShortRow hurwitzEndpointRow
  apply sum_congr rfl;intro h hh;apply sum_congr rfl;intro j hj
  have hpos : 0<h:=by have := (mem_Ioc.mp (mem_filter.mp hh).1).1;omega
  have jpos : 0<j:=by have := (mem_Ioc.mp (mem_filter.mp hj).1).1;omega
  have hu:=Nat.not_dvd_of_pos_of_lt hpos ((mem_Ioc.mp (mem_filter.mp hh).1).2.trans_lt cap)
  have ju:=Nat.not_dvd_of_pos_of_lt jpos ((mem_Ioc.mp (mem_filter.mp hj).1).2.trans_lt cap')
  simp only [hurwitzSieveUnitWeight,ite_eq_right hu,ite_eq_right ju]
  change (_*_)*_= _*(_*_)
  rw [mul_comm (_*_)]
  rfl

end YoungWu
end

-- FiniteFixedWindow
section
open Real Finset
namespace YoungWu

noncomputable def hurwitzFiniteConductorWindow (p K L : ℕ) (x X y Y : ℝ) (s t : Bool) : ℂ :=
  if hp : p.Prime then
    letI : Fact p.Prime:=⟨hp⟩
    let H:ℝ:=(p:ℝ)/L;let G:ℝ:=(p:ℝ)/K
    hurwitzDistinctPhysicalDiscrepancy p (hurwitzPhysicalShortWindow p K ⌊x*H⌋₊ ⌊X*H⌋₊ ×ˢ
      hurwitzPhysicalShortWindow p L ⌊y*G⌋₊ ⌊Y*G⌋₊) s t (hurwitzSignedRayWeight p (p^2))
  else 0

theorem hurwitz_finite_conductor_window (D : ℕ) (dp : 0 < D) {x X y Y : ℝ}
    (xp : 0<x) (xX : x<X) (yp : 0<y) (yY : y<Y) :
    ∃ T Q : ℝ,1≤T ∧ 0≤Q ∧ ∀ {p K : ℕ} [Fact p.Prime],p≠2 → 0<K →
    let L:=D*K
    T≤K → T*((K:ℝ)*L)≤p → ∀ s t : Bool,
    ‖hurwitzFiniteConductorWindow p K L x X y Y s t-
      hurwitzFixedConductorBox p K L x X y Y (s.xor t) s t‖≤Q*(1/(K:ℝ)+1/(L:ℝ)) := by
  let ρ:ℝ:=(D:ℝ)⁻¹
  have dr:=Nat.cast_pos (α:=ℝ).mpr dp
  have rp : 0 < ρ:=inv_pos.mpr dr
  have rin:=inv_pos.mpr rp
  let a:=min (ρ*(x/2)) (ρ⁻¹*(y/2))
  have ap : 0 < a:=lt_min (mul_pos rp (half_pos xp)) (mul_pos rin (half_pos yp))
  let B:=max X Y
  have b0 : 0 ≤ B:=(xp.le.trans xX.le).trans (le_max_left ..)
  let N:=⌈4*B⌉₊
  obtain ⟨Tx,Rx,tx,rx,dx⟩:=hurwitz_fixed_floor_geometry xp xX
  obtain ⟨Ty,Ry,ty,ry,dy⟩:=hurwitz_fixed_floor_geometry yp yY
  let T:=max (max (max Tx Ty) (3+B)) (max (2/x) (2/y))
  have t1 : 1 ≤ T:=tx.trans ((le_max_left ..).trans ((le_max_left ..).trans (le_max_left ..)))
  obtain ⟨C,c0,box⟩:=hurwitz_physical_short_endpoint_transfer N ap b0
  obtain ⟨E,e0,repl⟩:=hurwitz_distinct_physical_weight_replacement (B:=1) (by norm_num)
  refine ⟨T,C+E,t1,by positivity,?_⟩
  intro p K _ odd kp L tk scaled s t
  let H:ℝ:=(p:ℝ)/L
  let G:ℝ:=(p:ℝ)/K
  have hp:=(Fact.out:p.Prime).pos
  have pr:=Nat.cast_pos (α:=ℝ).mpr hp
  have kr:=Nat.cast_pos (α:=ℝ).mpr kp
  have lp : 0 < L:=Nat.mul_pos dp kp
  have lr:=Nat.cast_pos (α:=ℝ).mpr lp
  have k1 : 1 ≤ (K:ℝ):=by exact_mod_cast kp
  have l1 : 1 ≤ (L:ℝ):=by exact_mod_cast lp
  have kl : K ≤ L:=le_mul_of_one_le_left (Nat.zero_le K) (Nat.one_le_iff_ne_zero.mpr dp.ne')
  have hh : 0 < H:=div_pos pr lr
  have gg : 0 < G:=div_pos pr kr
  have tB : 3+B ≤ T:=(le_max_right ..).trans (le_max_left ..)
  have th : T≤H:=(le_div_iff₀ lr).mpr (by nlinarith only [scaled,mul_le_mul_of_nonneg_right k1 (mul_nonneg (zero_le_one.trans t1) lr.le)])
  have tg : T≤G:=(le_div_iff₀ kr).mpr (by nlinarith only [scaled,mul_le_mul_of_nonneg_right l1 (mul_nonneg (zero_le_one.trans t1) kr.le)])
  have hl : 2*(L:ℝ) < p:=(lt_div_iff₀ lr).mp (show 2 < H by linarith only [tB,th,b0])
  have hk : 2*(K:ℝ) < p:=(lt_div_iff₀ kr).mp (show 2 < G by linarith only [tB,tg,b0])
  have xg:=dx (H:=H) ((le_max_left ..).trans ((le_max_left ..).trans ((le_max_left ..).trans th)))
  have yg:=dy (H:=G) ((le_max_right ..).trans ((le_max_left ..).trans ((le_max_left ..).trans tg)))
  let u:=⌊x*H⌋₊;let U:=⌊X*H⌋₊;let v:=⌊y*G⌋₊;let V:=⌊Y*G⌋₊
  obtain ⟨up,uU,uR,au,UB⟩:=xg
  obtain ⟨vp,vV,vR,av,VB⟩:=yg
  have ratio : (K:ℝ)/L=ρ := by dsimp only [L,ρ];push_cast;field_simp
  have ca (k : ℕ) : ρ*(k/H)=(K:ℝ)*k/p := by rw [←ratio];dsimp only [H];field_simp
  have cb (k : ℕ) : ρ⁻¹*(k/G)=(L:ℝ)*k/p := by rw [←ratio];dsimp only [G];field_simp
  have lower₁ : a ≤ ρ*((u:ℝ)/H):=(min_le_left ..).trans (mul_le_mul_of_nonneg_left au rp.le)
  have lower₂ : a ≤ ρ⁻¹*((v:ℝ)/G):=(min_le_right ..).trans (mul_le_mul_of_nonneg_left av rin.le)
  have capU : U < p := by
    have e:=((UB.trans (le_max_left ..)).trans_lt (show B < (L:ℝ) by linarith only [tB,tk,(Nat.cast_le.mpr kl : (K:ℝ) ≤ L)]))
    have v:=(div_lt_iff₀ hh).mp e
    have h : (L:ℝ)*H=p:=by dsimp only [H];field_simp
    exact Nat.cast_lt.mp (v.trans_eq h)
  have capV : V < p := by
    have e:=((VB.trans (le_max_right ..)).trans_lt (show B < (K:ℝ) by linarith only [tB,tk]))
    have v:=(div_lt_iff₀ gg).mp e
    have h : (K:ℝ)*G=p:=by dsimp only [G];field_simp
    exact Nat.cast_lt.mp (v.trans_eq h)
  have geom (k l : ℝ) (kl : 0<k) (ll : 0<l) (a : ℝ) (aa : 0<a) (h : 2/a≤T) (scale : T*(k*l)≤p) :
      2*k≤a*((p:ℝ)/l) := by
    have r:= (mul_le_mul_of_nonneg_right h (mul_nonneg kl.le ll.le)).trans scale
    have c : (2*k)*l/a≤p := by convert r using 1;ring
    have u:=(div_le_iff₀ aa).mp c
    rw [←mul_div_assoc]
    exact (le_div_iff₀ ll).mpr (by linarith only [u])
  have xlo : 2*K≤u:=by
    apply Nat.le_floor;exact_mod_cast geom K L kr lr x xp ((le_max_left ..).trans (le_max_right ..)) scaled
  have ylo : 2*L≤v:=by
    apply Nat.le_floor;exact_mod_cast geom L K lr kr y yp ((le_max_right ..).trans (le_max_right ..)) (by simpa only [mul_comm (L:ℝ)] using scaled)
  have klp : K*L≤p := by exact_mod_cast (le_mul_of_one_le_left (mul_nonneg kr.le lr.le) t1).trans scaled
  have uB : (U:ℝ)*L/p≤B:=by simpa only [H,div_div_eq_mul_div] using UB.trans (le_max_left X Y)
  have vB : (V:ℝ)*K/p≤B:=by simpa only [G,div_div_eq_mul_div] using VB.trans (le_max_right X Y)
  have capN : U*(2*L)+V*(2*K)≤p*N := by
    have c:4*B≤(N:ℝ):=Nat.le_ceil _
    exact_mod_cast (show (U:ℝ)*(2*L)+(V:ℝ)*(2*K)≤p*N by nlinarith only [(div_le_iff₀ pr).mp uB,(div_le_iff₀ pr).mp vB,mul_le_mul_of_nonneg_right c pr.le])
  let S:=hurwitzPhysicalShortWindow p K u U ×ˢ hurwitzPhysicalShortWindow p L v V
  have sub : S⊆hurwitzRayPairs p (p^2):=product_subset_product ((filter_subset ..).trans (filter_subset ..)) ((filter_subset ..).trans (filter_subset ..))
  have r:=repl p S sub s t
  simp only [rpow_neg_one] at r
  rw [hurwitzFiniteConductorWindow,dite_eq_left (Fact.out:p.Prime)]
  change ‖hurwitzDistinctPhysicalDiscrepancy p S s t (hurwitzSignedRayWeight p (p^2))-hurwitzCenteredRadialBox p K L u U v V (s.xor t) s t‖≤_
  have e:=box odd kp lp (by exact_mod_cast hk) (by exact_mod_cast hl) capU capN klp
    ((lower₁.trans_eq (ca _)).trans_eq (by rw [mul_comm (K:ℝ)]))
    ((lower₂.trans_eq (cb _)).trans_eq (by rw [mul_comm (L:ℝ)])) uB vB (s.xor t) s t
  have side:=hurwitz_physical_short_window_box kp lp xlo ylo capU capV s t
  change hurwitzDistinctPhysicalDiscrepancy p S s t _=_ at side
  rw [←side] at e
  have inv : (p:ℝ)⁻¹≤1/(K:ℝ)+1/(L:ℝ) := by
    rw [←one_div]
    exact (one_div_le_one_div_of_le kr (by linarith only [hk,kr])).trans (le_add_of_nonneg_right (by positivity))
  exact (norm_sub_le_norm_sub_add_norm_sub ..).trans ((add_le_add r e).trans (by nlinarith only [mul_le_mul_of_nonneg_left inv e0]))
end YoungWu
end

-- FiniteAspectSum
section
open Real Finset Filter
open scoped Topology
namespace YoungWu

noncomputable def hurwitzFiniteAspectSum (p d : ℕ) (S : Finset ℕ) (x X y Y : ℝ) (s t : Bool) : ℂ :=
  ∑j∈S,hurwitzFiniteConductorWindow p (2^j) (2^(j+d)) x X y Y s t

theorem hurwitz_finite_aspect_difference (d : ℕ) {δ x X y Y : ℝ} (d0 : 0<δ) (du : δ≤1/2)
    (xp : 0<x) (xX : x<X) (yp : 0<y) (yY : y<Y) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ p : ℕ in atTop,p.Prime → ∀ S⊆hurwitzAngularInterior p δ,∀ s t : Bool,
    ‖hurwitzFiniteAspectSum p d S x X y Y s t-hurwitzFixedAspectSum p d S x X y Y (s.xor t) s t‖≤
    C*((1+log (p:ℝ)/log 2)/(p:ℝ)^δ) := by
  let D:ℕ:=2^d
  have dp:=Nat.two_pow_pos d
  obtain ⟨T,Q,t1,q0,F⟩:=hurwitz_finite_conductor_window D dp xp xX yp yY
  refine ⟨Q*((D:ℝ)+2),by positivity,?_⟩
  filter_upwards [(tendsto_rpow_atTop d0 |>.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (T*((D:ℝ)+2)),
    eventually_ge_atTop (3:ℕ)] with p ht hp
  intro prime S sub s t
  let _ : Fact p.Prime:=⟨prime⟩
  change T*((D:ℝ)+2)≤(p:ℝ)^δ at ht
  have t0:=zero_le_one.trans t1
  have pr:=Nat.cast_pos (α:=ℝ).mpr prime.pos
  have power:=rpow_pos_of_pos pr δ
  have Td:T≤(p:ℝ)^δ:=(le_mul_of_one_le_right t0 (by linarith only [Nat.cast_nonneg (α:=ℝ) D] : 1≤(D:ℝ)+2)).trans ht
  unfold hurwitzFiniteAspectSum hurwitzFixedAspectSum
  rw [←sum_sub_distrib]
  have step (j:ℕ) (hj:j∈S) : ‖hurwitzFiniteConductorWindow p (2^j) (2^(j+d)) x X y Y s t-
      hurwitzFixedConductorBox p (2^j) (2^(j+d)) x X y Y (s.xor t) s t‖≤Q*(((D:ℝ)+2)/(p:ℝ)^δ) := by
    obtain ⟨lo,_,_,gain⟩:=hurwitz_angular_interior_geometry prime.one_le dp d0 du (sub hj)
    let K:ℕ:=2^j;let L:ℕ:=D*K
    have lp : 0<L:=Nat.mul_pos dp (Nat.two_pow_pos _)
    have kr:=Nat.cast_pos (α:=ℝ).mpr (Nat.two_pow_pos j)
    have lr:=Nat.cast_pos (α:=ℝ).mpr lp
    change (p:ℝ)^δ≤(K:ℝ) at lo
    change (K:ℝ)*((D:ℝ)*K)/p+1/(K:ℝ)+1/((D:ℝ)*K)≤_ at gain
    have gl : (K:ℝ)*L/p+1/(K:ℝ)+1/(L:ℝ)≤((D:ℝ)+2)/(p:ℝ)^δ:=by simpa only [L,Nat.cast_mul] using gain
    have z:(K:ℝ)*L/p≤((D:ℝ)+2)/(p:ℝ)^δ:=by linarith only [gl,one_div_nonneg.mpr kr.le,one_div_nonneg.mpr lr.le]
    have scale:T*((K:ℝ)*L)≤p:=by
      have u:=mul_le_mul_of_nonneg_left z t0
      have v:(T*(((D:ℝ)+2)/(p:ℝ)^δ))≤1:=by rw [←mul_div_assoc];exact (div_le_one power).mpr ht
      rw [←mul_div_assoc] at u
      exact (div_le_one pr).mp (u.trans v)
    have eq : 2^(j+d)=D*K:=by dsimp only [D,K];rw [pow_add,mul_comm]
    rw [eq]
    apply (F (K:=K) (by omega) (Nat.two_pow_pos _) (Td.trans lo) scale s t).trans
    exact mul_le_mul_of_nonneg_left (by linarith only [gl,div_nonneg (mul_nonneg kr.le lr.le) pr.le]) q0
  have total:=(norm_sum_le ..).trans (sum_le_sum step)
  rw [sum_const,nsmul_eq_mul] at total
  have sz:=(Nat.cast_le.mpr (card_le_card sub) : (S.card:ℝ) ≤ _).trans (hurwitz_angular_interior_card p δ)
  exact total.trans ((mul_le_mul_of_nonneg_right sz (by positivity)).trans_eq (by ring))

theorem hurwitz_finite_aspect_linear_limit (d : ℕ) {δ x X y Y : ℝ} (dp : 0<δ) (du : δ≤1/4)
    (xp : 0<x) (xX : x<X) (yp : 0<y) (yY : y<Y) (s t : Bool) :
    Tendsto (fun p : ℕ=>hurwitzFiniteAspectSum p d (hurwitzAngularInterior p δ) x X y Y s t/(log (p:ℝ):ℂ))
      (atTop ⊓ Filter.principal {p : ℕ | p.Prime})
      (𝓝 ((((1/2-2*δ)/log 2:ℝ):ℂ)*hurwitzNormalizedBoxMain ((2^d:ℕ):ℝ)⁻¹ x X y Y ⌈4*max X Y⌉₊ (s.xor t) s t)) := by
  let L:Filter ℕ:=atTop ⊓ Filter.principal {p : ℕ | p.Prime}
  let A (p:ℕ):=hurwitzFiniteAspectSum p d (hurwitzAngularInterior p δ) x X y Y s t
  let B (p:ℕ):=hurwitzFixedAspectSum p d (hurwitzAngularInterior p δ) x X y Y (s.xor t) s t
  obtain ⟨C,c0,F⟩:=hurwitz_finite_aspect_difference d dp (by linarith : δ≤1/2) xp xX yp yY
  have lim:= (hurwitz_angular_log_price dp).const_mul C
  rw [mul_zero] at lim
  have prime : ∀ᶠ p : ℕ in L,p.Prime := (eventually_principal.mpr (fun _ h=>h)).filter_mono inf_le_right
  have lg:=tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have near : ∀ᶠ p:ℕ in L,‖A p-B p‖≤C*((1+log (p:ℝ)/log 2)*(3+log (9*p:ℝ))^4/(p:ℝ)^δ) := by
    filter_upwards [prime,F.filter_mono (show L≤atTop from inf_le_left)] with p hp f
    have p1 : (1:ℝ)≤p:=by exact_mod_cast hp.one_le
    have z : 1≤3+log (9*p:ℝ):=by linarith only [log_nonneg (by linarith only [p1] : (1:ℝ)≤9*p)]
    exact (f hp _ Subset.rfl s t).trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (by positivity [log_nonneg p1,log_nonneg (by norm_num : (1:ℝ)≤2)]) (one_le_pow₀ z)) (rpow_nonneg (Nat.cast_nonneg _) _)) c0)
  have err:Tendsto (fun p=>A p-B p) L (𝓝 0):=tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (.of_forall (fun _=>norm_nonneg _)) near (lim.mono_left inf_le_left))
  have inv:=((tendsto_inv_atTop_zero.comp lg).ofReal.mono_left (show L≤atTop from inf_le_left))
  have div:=err.mul inv
  have fixed:=hurwitz_fixed_aspect_linear_limit d dp du xp xX yp yY (s.xor t) s t
  have total:=div.add fixed
  rw [zero_mul,zero_add] at total
  apply total.congr;intro p
  change (A p-B p)*((log (p:ℝ))⁻¹:ℝ)+B p/(log (p:ℝ):ℂ)=A p/(log (p:ℝ):ℂ)
  push_cast;ring

end YoungWu
end

-- FiniteOwnWindow
section
open Real Finset Filter
open scoped Classical ComplexConjugate
namespace YoungWu

noncomputable def hurwitzFiniteOwnWindow (p K L : ℕ) (α β γ η : ℝ) (s t : Bool) : ℂ :=
  if hp:p.Prime then
    letI : Fact p.Prime:=⟨hp⟩
    hurwitzDistinctPhysicalDiscrepancy p
      (hurwitzPhysicalShortWindow p K ⌊α*((p:ℝ)/K)⌋₊ ⌊β*((p:ℝ)/K)⌋₊ ×ˢ
       hurwitzPhysicalShortWindow p L ⌊γ*((p:ℝ)/L)⌋₊ ⌊η*((p:ℝ)/L)⌋₊) s t (hurwitzSignedRayWeight p (p^2))
  else 0

theorem hurwitz_finite_own_window_box {p K L : ℕ} (kp : 0 < K) (lp : 0 < L)
    (α β γ η : ℝ) (s t : Bool) :
    let ρ:ℝ:=(K:ℝ)/L
    hurwitzFiniteOwnWindow p K L α β γ η s t=hurwitzFiniteConductorWindow p K L (α/ρ) (β/ρ) (ρ*γ) (ρ*η) s t := by
  intro ρ
  have kr:=(Nat.cast_pos (α:=ℝ).mpr kp).ne'
  have lr:=(Nat.cast_pos (α:=ℝ).mpr lp).ne'
  have a (b : ℝ) : b/ρ*((p:ℝ)/L)=b*((p:ℝ)/K) := by dsimp only [ρ];field_simp
  have c (b : ℝ) : ρ*b*((p:ℝ)/K)=b*((p:ℝ)/L) := by dsimp only [ρ];field_simp
  unfold hurwitzFiniteOwnWindow hurwitzFiniteConductorWindow
  simp only [a,c]

theorem hurwitz_distinct_physical_swap (p : ℕ) [Fact p.Prime] (A B : Finset (ℕ×ℕ))
    (s t : Bool) (W : HurwitzSignedRay→ℂ) :
    hurwitzDistinctPhysicalDiscrepancy p (A×ˢB) s t W=conj (hurwitzDistinctPhysicalDiscrepancy p (B×ˢA) t s W) := by
  unfold hurwitzDistinctPhysicalDiscrepancy
  simp only [sum_product,map_sum];rw [sum_comm]
  apply sum_congr rfl;intro l _;apply sum_congr rfl;intro k _
  have h : (k≠l ∧ hurwitzSignedRayResidue p (k,s)=hurwitzSignedRayResidue p (l,t)) ↔
      (l≠k ∧ hurwitzSignedRayResidue p (l,t)=hurwitzSignedRayResidue p (k,s)):=and_congr ne_comm eq_comm
  simp only [if_congr h rfl rfl,map_mul,Complex.conj_ofReal,Complex.conj_conj]
  ring

theorem hurwitz_finite_own_window_swap (p K L : ℕ) (α β γ η : ℝ) (s t : Bool) :
    hurwitzFiniteOwnWindow p K L α β γ η s t=conj (hurwitzFiniteOwnWindow p L K γ η α β t s) := by
  unfold hurwitzFiniteOwnWindow
  split <;> rename_i h
  · let _ : Fact p.Prime:=⟨h⟩
    exact hurwitz_distinct_physical_swap p _ _ s t _
  · simp

end YoungWu
end

-- TwoShortInterior
section
open Finset Filter Real
open scoped Topology
namespace YoungWu

noncomputable def hurwitzTwoShortInterior (p : ℕ) (δ : ℝ) (d : ℕ) :=
  (hurwitzAngularInterior p δ).filter (fun j=>j+d∈hurwitzAngularInterior p δ)

theorem hurwitz_two_short_missing {p:ℕ} (pp:1<p) {δ:ℝ} (dp:0<δ) (du:δ≤1/4) (d:ℕ) :
    ((hurwitzAngularInterior p δ)\(hurwitzTwoShortInterior p δ d)).card≤d+1 := by
  unfold hurwitzTwoShortInterior
  rw [hurwitz_angular_interior_interval pp dp du]
  let b:=⌊(1/2-δ)*log (p:ℝ)/log 2⌋₊
  let a:=⌈δ*log (p:ℝ)/log 2⌉₊
  change ((Icc a b)\((Icc a b).filter _)).card≤_
  have sub : (Icc a b)\((Icc a b).filter (fun j=>j+d∈Icc a b))⊆Icc (b-d) b := by
    intro j hj
    obtain ⟨m,n⟩:=mem_sdiff.mp hj
    obtain ⟨lo,hi⟩:=mem_Icc.mp m
    have o : ¬(a≤j+d ∧ j+d≤b):=fun h=>n (mem_filter.mpr ⟨m,mem_Icc.mpr h⟩)
    exact mem_Icc.mpr ⟨by omega,hi⟩
  exact (card_le_card sub).trans (by rw [Nat.card_Icc];omega)

theorem hurwitz_finite_missing_linear_limit (d : ℕ) {δ x X y Y : ℝ} (dp : 0<δ) (du : δ≤1/4)
    (xp : 0<x) (xX : x<X) (yp : 0<y) (yY : y<Y) (s t : Bool) :
    Tendsto (fun p : ℕ=>hurwitzFiniteAspectSum p d (hurwitzTwoShortInterior p δ d) x X y Y s t/(log (p:ℝ):ℂ))
      (atTop ⊓ Filter.principal {p : ℕ | p.Prime})
      (𝓝 ((((1/2-2*δ)/log 2:ℝ):ℂ)*hurwitzNormalizedBoxMain ((2^d:ℕ):ℝ)⁻¹ x X y Y ⌈4*max X Y⌉₊ (s.xor t) s t)) := by
  let L:Filter ℕ:=atTop ⊓ Filter.principal {p : ℕ | p.Prime}
  let S (p:ℕ):=hurwitzAngularInterior p δ\hurwitzTwoShortInterior p δ d
  let main:=hurwitzNormalizedBoxMain ((2^d:ℕ):ℝ)⁻¹ x X y Y ⌈4*max X Y⌉₊ (s.xor t) s t
  let F (p:ℕ):=hurwitzFiniteAspectSum p d (S p) x X y Y s t
  have d1:δ≤1/2:=by linarith
  obtain ⟨A,a0,H⟩:=hurwitz_finite_aspect_difference d dp d1 xp xX yp yY
  obtain ⟨B,b0,G⟩:=hurwitz_fixed_aspect_sum_bound d dp d1 xp xX yp yY
  have sg:=hurwitz_angular_log_price dp
  have small:=sg.eventually_le_const (by norm_num : (0:ℝ)<1)
  have prime : ∀ᶠ p : ℕ in L,p.Prime := (eventually_principal.mpr (fun _ h=>h)).filter_mono inf_le_right
  have bounded : ∀ᶠ p:ℕ in L,‖F p‖≤A+B+(d+1:ℝ)*‖main‖ := by
    filter_upwards [prime,(H.and (G.and small)).filter_mono (show L≤atTop from inf_le_left)] with p hp hab
    have h:=hab.1 hp (S p) sdiff_subset s t
    have g:=hab.2.1 hp (S p) sdiff_subset (s.xor t) s t
    have p1:(1:ℝ)≤p:=by exact_mod_cast hp.one_le
    have z : 1≤3+log (9*p:ℝ):=by linarith only [log_nonneg (by linarith only [p1] : (1:ℝ)≤9*p)]
    have ht := (div_le_div_of_nonneg_right (le_mul_of_one_le_right
      (by positivity [log_nonneg p1,log_nonneg (by norm_num : (1:ℝ)≤2)] : 0≤1+log (p:ℝ)/log 2) (one_le_pow₀ z (n:=4))) (rpow_nonneg (Nat.cast_nonneg p) δ)).trans hab.2.2
    have hs:= (mul_le_mul_of_nonneg_left ht a0).trans_eq (mul_one A)
    have gs:= (mul_le_mul_of_nonneg_left hab.2.2 b0).trans_eq (mul_one B)
    have m:=hurwitz_two_short_missing hp.one_lt dp du d
    have count: ‖((S p).card:ℂ)*main‖≤((d:ℝ)+1)*‖main‖:=by
      rw [norm_mul,Complex.norm_natCast];exact mul_le_mul_of_nonneg_right (by exact_mod_cast m) (norm_nonneg _)
    let M:=hurwitzFixedAspectSum p d (S p) x X y Y (s.xor t) s t
    have cor:‖F p-M‖≤A:=h.trans hs
    have err:‖M-((S p).card:ℂ)*main‖≤B:=g.trans gs
    have full:‖F p-((S p).card:ℂ)*main‖≤A+B:=(norm_sub_le_norm_sub_add_norm_sub _ M _).trans (add_le_add cor err)
    have tr:=norm_sub_le_norm_sub_add_norm_sub (F p) (((S p).card:ℂ)*main) 0
    simp only [sub_zero] at tr
    exact tr.trans (add_le_add full count)
  have logp:=tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have lim:=((tendsto_inv_atTop_zero.comp logp).const_mul (A+B+(d+1:ℝ)*‖main‖)).mono_left (show L≤atTop from inf_le_left)
  rw [mul_zero] at lim
  have negligible : Tendsto (fun p=>F p/(log (p:ℝ):ℂ)) L (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (.of_forall (fun _=>norm_nonneg _)) _ lim
    filter_upwards [bounded,prime] with p hb hp
    have lp:=log_pos (show (1:ℝ)<p by exact_mod_cast hp.one_lt)
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos lp,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hb (inv_nonneg.mpr lp.le)
  have tot:=(hurwitz_finite_aspect_linear_limit d dp du xp xX yp yY s t).sub negligible
  rw [sub_zero] at tot
  apply tot.congr;intro p
  rw [←sub_div]
  congr 1
  unfold F hurwitzFiniteAspectSum
  have sub:hurwitzTwoShortInterior p δ d⊆hurwitzAngularInterior p δ:=filter_subset ..
  exact sub_eq_iff_eq_add.mpr (by rw [add_comm];exact (sum_sdiff sub).symm)

end YoungWu
end

-- PhysicalShortSectors
section
open Finset Real
open scoped Classical
namespace YoungWu

def hurwitzShortIndexPair (z : HurwitzRayLevelPair) : ℕ×ℕ :=
  ((hurwitzOrientedLevel z.1).2,(hurwitzOrientedLevel z.2).2)

noncomputable def hurwitzPhysicalShortSectors (p : ℕ) (α β γ η : ℝ) (T : Finset (ℕ×ℕ)) :=
  (hurwitzForwardRays p ×ˢ hurwitzForwardRays p).filter (fun z=>
    hurwitzShortIndexPair z∈T ∧
    z.1.1∈Ioc (hurwitzRadialCut p (hurwitzOrientedLevel z.1) α) (hurwitzRadialCut p (hurwitzOrientedLevel z.1) β) ∧
    z.2.1∈Ioc (hurwitzRadialCut p (hurwitzOrientedLevel z.2) γ) (hurwitzRadialCut p (hurwitzOrientedLevel z.2) η))

private theorem short_index {p:ℕ} {z:ℕ×ℕ} (hz:z∈hurwitzForwardRays p) (j:ℕ) :
    (hurwitzOrientedLevel z).2=j ↔ z.2∈Ico (2^j) (2*2^j) := by
  obtain ⟨u,hk⟩:=mem_filter.mp hz
  obtain ⟨_,kp,_,_⟩:=hurwitz_second_ray_facts (mem_filter.mp u).1
  constructor
  · intro e
    have g:=hurwitz_oriented_level kp hk
    exact mem_Ico.mpr ⟨e ▸ g.2.2.1,e ▸ g.2.2.2.1⟩
  · intro m
    obtain ⟨lo,hi⟩:=mem_Ico.mp m
    exact Nat.log_eq_of_pow_le_of_lt_pow lo (by simpa only [pow_succ,mul_comm _ 2] using hi)

theorem hurwitz_physical_short_sectors_sum (p : ℕ) [Fact p.Prime] (α β γ η : ℝ) (T : Finset (ℕ×ℕ)) (s t : Bool) :
    hurwitzDistinctPhysicalDiscrepancy p (hurwitzPhysicalShortSectors p α β γ η T) s t (hurwitzSignedRayWeight p (p^2))=
      ∑ q∈T,hurwitzFiniteOwnWindow p (2^q.1) (2^q.2) α β γ η s t := by
  let S:=hurwitzPhysicalShortSectors p α β γ η T
  have hit (z : HurwitzRayLevelPair) (m:z∈S) : hurwitzShortIndexPair z∈T:=(mem_filter.mp m).2.1
  let V (j:ℕ) (a b:ℝ):=hurwitzPhysicalShortWindow p (2^j) ⌊a*((p:ℝ)/(2:ℝ)^j)⌋₊ ⌊b*((p:ℝ)/(2:ℝ)^j)⌋₊
  have eq (q : ℕ×ℕ) (hq:q∈T) : S.filter (fun z=>hurwitzShortIndexPair z=q)=V q.1 α β ×ˢ V q.2 γ η := by
    ext z
    constructor
    · intro hz
      obtain ⟨m,e⟩:=mem_filter.mp hz
      obtain ⟨pair,_,l,r⟩:=mem_filter.mp m
      obtain ⟨ma,mb⟩:=mem_product.mp pair
      have a:(hurwitzOrientedLevel z.1).2=q.1:=by simpa only [hurwitzShortIndexPair] using (Prod.ext_iff.mp e).1
      have b:(hurwitzOrientedLevel z.2).2=q.2:=by simpa only [hurwitzShortIndexPair] using (Prod.ext_iff.mp e).2
      dsimp only [hurwitzRadialCut] at l r
      rw [a] at l;rw [b] at r
      exact mem_product.mpr ⟨mem_filter.mpr ⟨ma,(short_index ma q.1).mp a,l⟩,mem_filter.mpr ⟨mb,(short_index mb q.2).mp b,r⟩⟩
    · intro hz
      obtain ⟨a,b⟩:=mem_product.mp hz
      obtain ⟨ma,ka,la⟩:=mem_filter.mp a
      obtain ⟨mb,kb,lb⟩:=mem_filter.mp b
      have e₁:=(short_index ma q.1).mpr ka;have e₂:=(short_index mb q.2).mpr kb
      have eq : hurwitzShortIndexPair z=q:=Prod.ext e₁ e₂
      apply mem_filter.mpr;refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ma,mb⟩,eq ▸ hq,?_,?_⟩,eq⟩
      · dsimp only [hurwitzRadialCut];rwa [e₁]
      · dsimp only [hurwitzRadialCut];rwa [e₂]
  unfold hurwitzDistinctPhysicalDiscrepancy
  rw [←sum_fiberwise_of_maps_to hit]
  apply sum_congr rfl;intro q hq
  rw [eq q hq,hurwitzFiniteOwnWindow,dite_eq_left (Fact.out:p.Prime)]
  dsimp only [V,hurwitzDistinctPhysicalDiscrepancy];push_cast;rfl

end YoungWu
end
