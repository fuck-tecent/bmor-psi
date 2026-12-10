import Conjectures.TwinPrimes.GouRatiosFixedShifts.MellinPairing
import Conjectures.TwinPrimes.GouRatiosFixedShifts.MomentError
import Conjectures.TwinPrimes.GouRatiosFixedShifts.PolynomialIntegral

open scoped Topology SchwartzMap
open Real Complex Set Filter MeasureTheory
namespace GouFixed.Energy
noncomputable section

def line (η X κ ρ t : ℝ) : ℂ := invTau * ∫ u : ℝ, (X:ℂ)^(vert η u)*
  mellin (fun x => (Window.radial κ ρ x:ℂ)) (vert η u)*
  Arithmetic.negLogDerivZeta (vert (1/2+η) (t+u))

def pole (X κ ρ t : ℝ) : ℂ :=
  (X:ℂ)^(vert (1/2) (-t))*mellin (fun x => (Window.radial κ ρ x:ℂ)) (vert (1/2) (-t))

def actual (X κ ρ t : ℝ) : ℂ := ∑' n:ℕ, if n=0 then 0 else
    Arithmetic.coeff (vert (1/2) t) n * (Window.radial κ ρ ((n:ℝ)/X):ℂ)

lemma split {η X κ ρ : ℝ} (hη : 0<η) (hη' : η≤1/50) (hx : 1≤X)
    (hk : 1≤κ) (hr : 0<ρ) (hRH : RiemannHypothesis) (t:ℝ) :
    actual X κ ρ t = pole X κ ρ t + line η X κ ρ t := by
  have e1 : 1-vert (1/2) t = vert (1/2) (-t) := by unfold vert; push_cast; ring
  have e2 (y:ℝ) : vert (1/2) t+vert η y=vert (1/2+η) (t+y) := by unfold vert; push_cast; ring
  have H := Arithmetic.polynomial_integral hη (by linarith : η<1/2) hx hRH (vert (1/2) t)
    (by simp [vert]) _ ((Window.radial_smooth hk hr).of_le (by simp)) (Window.radial_support hk hr.le) 
  dsimp only at H
  rw [e1,Complex.real_smul] at H
  unfold actual line pole
  refine H.trans ?_
  congr 2
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [← e2 y]
  rfl

lemma line_integral_swap {μ:Measure ℝ} [SFinite μ]
    (g : ℝ→ℂ) (A B : ℝ→ℝ→ℂ) (w p : ℝ→ℝ)
    (hg : AEStronglyMeasurable g μ) (hA : Measurable (fun z:ℝ×ℝ => A z.1 z.2))
    (hB : Measurable (fun z:ℝ×ℝ => B z.1 z.2)) (hw : Integrable w) (hw0 : ∀ u,0≤w u)
    (hp : Integrable (fun t => ‖g t‖*p t^2) μ) (hp0 : ∀ t,0≤p t)
    (hbA : ∀ t u, ‖A t u‖≤p t*w u) (hbB : ∀ t u, ‖B t u‖≤p t*w u) :
    Integrable (fun q:ℝ×ℝ => ∫ t, g t*(A t q.1*B t q.2) ∂μ) (volume.prod volume) ∧
    (∫ t, g t*((∫ u,A t u)*(∫ v,B t v)) ∂μ) =
      ∫ u, ∫ v, ∫ t, g t*(A t u*B t v) ∂μ := by
  let F (P:ℝ×(ℝ×ℝ)) := g P.1*(A P.1 P.2.1*B P.1 P.2.2)
  have hi : Integrable F (μ.prod (volume.prod volume)) := by
    have hbase := hp.mul_prod (hw.mul_prod hw)
    have hm : AEStronglyMeasurable F (μ.prod (volume.prod volume)) :=
      hg.comp_fst.mul (((hA.comp (measurable_fst.prodMk measurable_snd.fst)).aestronglyMeasurable).mul
        ((hB.comp (measurable_fst.prodMk measurable_snd.snd)).aestronglyMeasurable))
    apply hbase.mono' hm
    refine .of_forall fun ⟨t,u,v⟩ => ?_
    change ‖g t*(A t u*B t v)‖ ≤ (‖g t‖*p t^2)*(w u*w v)
    rw [norm_mul,norm_mul]
    calc _ ≤ ‖g t‖*((p t*w u)*(p t*w v)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (hbA t u) (hbB t v) (norm_nonneg _) (mul_nonneg (hp0 t) (hw0 u))) (norm_nonneg _)
         _ = _ := by ring
  have hEq (t:ℝ) : g t*((∫u,A t u)*(∫v,B t v)) = ∫ q : ℝ×ℝ, F (t,q) := by
    rw [← integral_prod_mul,← integral_const_mul]; rfl
  refine ⟨hi.integral_prod_right,?_⟩
  simp_rw [hEq]
  rw [integral_integral_swap hi]
  exact integral_prod _ hi.integral_prod_right

lemma normalized_weight {h m : ℕ} (hh : 0<h) (hm : 0 < m) {η : ℝ} (hη : 0<η) (hη' : 2*η<1)
    {κ ρ:ℝ} (hk : 1≤κ) (hr : 0<ρ) (hcap : κ*2^ρ≤1+1/(8*((h:ℝ)+1))) :
    let W := fun x:ℝ => (Window.radial κ ρ x:ℂ)
    let M := fun u => mellin W (vert η u)
    let G := fun y => Model.D (vert (2*η) y)*mellin (fun x=> (Detector.lobe h m x:ℂ)) (vert (2*η) y)
    invTau^2*(∫ u:ℝ,∫ v:ℝ,M u*M v*G (u+v)) =
      seriesCoeff h*(∫ x in Ioi (0:ℝ), W x*W x/(x:ℂ)) := by
  intro W M G
  have hrad := Window.radial_smooth hk hr
  have hsup := Window.radial_support hk hr.le
  have hc : Continuous W := Complex.continuous_ofReal.comp hrad.continuous
  have hM := (CompactMellin.compact_mellin_regular _ hrad.continuous _ _ hsup (η:ℂ) hη).1
  have hV := CompactMellin.compact_mellin_finite_verticalIntegrable _ (hrad.of_le (by simp)) _ _ hsup η hη
  have hW2 : MellinConvergent (fun x => W x*W x) (2*η:ℝ) := by
    let r := Window.radial κ ρ
    have hs : Function.support (r*r) ⊆ Icc 1 (κ*2^ρ) := fun _ hx => hsup <| left_ne_zero_of_mul hx
    have H := (CompactMellin.compact_mellin_regular (r*r) (hrad.continuous.mul hrad.continuous) _ _ hs _ (by change 0<2*η; linarith : 0<((2*η:ℝ):ℂ).re)).1
    simpa only [Pi.mul_apply, Complex.ofReal_mul] using H
  obtain ⟨hg,hi,B,hB⟩ := model_line_bounds (by linarith : 0<2*η) hη'
    ((Detector.smooth_iter (Detector.smooth_seed h m) m).of_le (by simp))
    (Detector.supp_lobe h m)
  apply model_double_pair hc hM hV hW2 hg hi hB
  intro x _ hx
  have hx' : Window.radial κ ρ x≠0 := by intro h; exact hx (by simp [W,h])
  have hmem := hsup hx'
  have H := Detector.model_lobe (by linarith : 0<2*η) hη' hh hm hmem.1 (hmem.2.trans hcap)
  refine Eq.trans ?_ H
  change invTau*_ = invTau*_
  congr 1
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp [G,vert,Detector.lobe]
  ring

def theta (η X κ ρ u : ℝ) := (X:ℂ)^(vert η u)*mellin (fun x => (Window.radial κ ρ x:ℂ)) (vert η u)

def L (η r : ℝ) := Arithmetic.negLogDerivZeta (vert (1/2+η) r)

def G (η : ℝ) (h m : ℕ) (y:ℝ) := Model.D (vert (2*η) y) * mellin (fun t=> (Detector.lobe h m t:ℂ)) (vert (2*η) y)

theorem continuous_L {η : ℝ} (hη : 0<η) (hη' : η≤1/50) (hRH : RiemannHypothesis) :
    Continuous (L η) := by
  have H := (GouLegendre.Zl_line_continuous hRH (by linarith : 1/2<1/2+η) (by linarith : 1/2+η<1)).neg
  convert H using 1
  ext r
  exact neg_div _ _

theorem L_growth {η : ℝ} (hη : 0<η) (hη' : η≤1/50) (hRH : RiemannHypothesis) :
    ∃ K:ℝ, 0<K ∧ ∀ t:ℝ, ‖L η t‖ ≤ K*(1+|t|) := by
  obtain ⟨K,hK,H⟩ := GouLegendre.Zl_line_bound hRH (by linarith : 1/2<1/2+η) (by linarith : 1/2+η<1) one_pos
  refine ⟨K,hK,fun t=>?_⟩
  simpa only [L,vert,Arithmetic.negLogDerivZeta,neg_div,norm_neg,Real.rpow_one,GouLegendre.Zl] using H t

theorem schwartz_growth_integrable (g : 𝓢(ℝ,ℂ)) {K T : ℝ} (_hK : 0≤K) (hT : 0≤T) :
    Integrable (fun r:ℝ => ‖g r‖*(K*(1+T*|r|))^2) := by
  let A (r:ℝ) := ‖g r‖
  let B (r:ℝ) := ‖r‖^2 * ‖g r‖
  have hi := (g.integrable.norm.add (g.integrable_pow_mul volume 2)).const_mul (2*K^2*(1+T)^2)
  refine hi.mono' (by fun_prop) (.of_forall fun r => ?_)
  change ‖‖g r‖*(K*(1+T*|r|))^2‖ ≤ 2*K^2*(1+T)^2*(A r+B r)
  rw [Real.norm_of_nonneg (by positivity)]
  have he : (1+T*|r|)^2 ≤ (1+T)^2*(1+|r|)^2 := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [abs_nonneg r]) _
  have hq : (1+|r|)^2 ≤ 2*(1+|r|^2) := by nlinarith [sq_nonneg (1-|r|)]
  dsimp [A,B]
  nlinarith only [mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_left hq (sq_nonneg _))) (by positivity : 0≤K^2*‖g r‖)]

private theorem D_block {η X : ℝ} (hη : 0<η) (hη' : η≤1/50) (hx : 0<X)
    (hRH : RiemannHypothesis) {h m : ℕ} (hh : 0 < h) (u v : ℝ) :
    let T := 2*Real.pi*X
    let z := vert (2*η) (u+v)
    let g := Detector.weight h m
    (X:ℂ)^z * (∫ r in Ioi (0:ℝ), g r*(L η (T*r+u)*L η (-T*r+v))) =
      (X:ℂ)^z*(∫ r in Ioi (0:ℝ), g r*pairError η u v (T*r)) + G η h m (u+v) := by
  intro T z g
  have hR : z.re=2*η := by simp [z,vert]
  have hS : 0<z.re := by linarith
  have hS' : z.re<1 := by linarith
  have hT : 0<T := by dsimp [T]; positivity
  let l (r:ℝ) := L η (T*r+u)*L η (-T*r+v)
  have hL := continuous_L hη hη' hRH
  have hcont : Continuous l := (hL.comp (f:=fun r:ℝ=>T*r+u) (by fun_prop)).mul
    (hL.comp (f:=fun r:ℝ=> -T*r+v) (by fun_prop))
  have hg := Detector.weight_integrable h m
  obtain ⟨K,hK,hbound⟩ := L_growth hη hη' hRH
  let B := K*(1+|u|+|v|)
  have hb : 0≤B := by dsimp [B]; positivity
  have bd (r a:ℝ) : ‖L η (r+a)‖ ≤ (K*(1+|a|))*(1+|r|) := by
    refine (hbound _).trans ?_
    have h1 := abs_add_le r a
    nlinarith only [mul_le_mul_of_nonneg_left h1 hK.le,
      mul_nonneg hK.le (mul_nonneg (abs_nonneg a) (abs_nonneg r))]
  have hl : IntegrableOn (fun r=>g r*l r) (Ioi 0) := by
    apply (schwartz_growth_integrable (Detector.weightSch h m) hb hT.le).integrableOn.mono'
      (hg.aestronglyMeasurable.mul hcont.aestronglyMeasurable).restrict
    refine .of_forall fun r => ?_
    have b1 := bd (T*r) u
    have b2 := bd (-T*r) v
    rw [abs_mul,abs_of_pos hT] at b1
    rw [abs_mul,abs_neg,abs_of_pos hT] at b2
    have hu : K*(1+|u|) ≤ B := by dsimp [B]; exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg v]) hK.le
    have hv : K*(1+|v|) ≤ B := by dsimp [B]; exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg u]) hK.le
    have hbound' : ‖l r‖ ≤ (B*(1+T*|r|))^2 := by
      dsimp only [l]; rw [norm_mul,pow_two]
      exact mul_le_mul (b1.trans (mul_le_mul_of_nonneg_right hu (by positivity)))
        (b2.trans (mul_le_mul_of_nonneg_right hv (by positivity))) (norm_nonneg _) (by positivity)
    change ‖g r*l r‖≤‖g r‖*_
    rw [norm_mul]
    gcongr
  have hw := Detector.weight_mellin h m (s:=1-z) (by rw [Complex.sub_re,Complex.one_re]; linarith)
  let c := GouLegendre.Cfun z*(X:ℂ)^(-z)
  have hi : IntegrableOn (fun r:ℝ => c*((r:ℂ)^(-z)*g r)) (Ioi 0) := by
    have hw' : IntegrableOn (fun r:ℝ => (r:ℂ)^(-z)*g r) (Ioi 0) := by
      simpa only [MellinConvergent,show 1-z-1= -z by ring,smul_eq_mul] using hw
    exact hw'.const_mul c
  have eqr {r:ℝ} (hr:0<r) : g r*pairError η u v (T*r) =
      g r*l r - (GouLegendre.Pfun z*g r + c*((r:ℂ)^(-z)*g r)) := by
    have hTπ : T*r/(2*Real.pi) = X*r := by dsimp [T]; field_simp
    simp only [pairError, hTπ, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx.le hr.le]
    dsimp [l,c,L,z,vert,Arithmetic.negLogDerivZeta,GouLegendre.Zl]
    rw [show v-T*r= -T*r+v by ring]
    push_cast
    ring
  have hpI : IntegrableOn (fun r => GouLegendre.Pfun z*g r) (Ioi 0) := hg.integrableOn.const_mul _
  have hsI : IntegrableOn (fun r:ℝ => GouLegendre.Pfun z*g r+c*((r:ℂ)^(-z)*g r)) (Ioi 0) := hpI.add hi
  have hint : (∫ r in Ioi (0:ℝ), g r*pairError η u v (T*r)) =
      (∫ r in Ioi (0:ℝ), g r*l r) - c*mellin g (1-z) := by
    calc _ = ∫ r in Ioi (0:ℝ), g r*l r - (GouLegendre.Pfun z*g r + c*((r:ℂ)^(-z)*g r)) :=
            setIntegral_congr_fun measurableSet_Ioi (fun _ hr => eqr hr)
         _ = _ := by
            rw [integral_sub hl hsI,integral_add hpI hi,
              integral_const_mul,Detector.weight_mean_zero hh,mul_zero,zero_add,integral_const_mul]
            simp only [mellin,show 1-z-1= -z by ring,smul_eq_mul]
  rw [hint,mul_sub]
  have hn : (X:ℂ)^z≠0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  have hc : (X:ℂ)^z*c=GouLegendre.Cfun z := by dsimp [c]; rw [Complex.cpow_neg]; field_simp
  change _ = _ - (X:ℂ)^z*(c*mellin g (1-z)) + _
  rw [← mul_assoc ((X:ℂ)^z) c, hc,Detector.kernel_identity hh hS hS']
  change _ = _ - G η h m (u+v) + _
  ring

theorem line_energy {ω η d : ℝ} (hω : 0<ω) (hω' : ω≤1/2)
    (hRC : GouLegendre.RC ω) (hRH : RiemannHypothesis) (hη : 0<η) (hη' : η≤1/50)
    (hηω : η<ω) (hd : 0≤d) (hd' : d<1/2) {h m : ℕ} (hh : 0 < h)
    (horder : d*(2*(m+2:ℕ)+4)-(m+2:ℕ) ≤ -ω) :
    ∃ C : ℝ, 0<C ∧ ∀ κ X : ℝ, 1≤κ → κ≤2 → 1≤X →
    let ρ := X^(-d)
    let T := 2*Real.pi*X
    let g := Detector.weight h (m+1)
    let W (u:ℝ) : ℂ := Window.radial κ ρ u
    κ*2^ρ≤1+1/(8*((h:ℝ)+1)) →
    ‖(∫ r in Ioi (0:ℝ), g r*(line η X κ ρ (T*r)*line η X κ ρ (-(T*r)))) -
        seriesCoeff h * ∫ x in Ioi (0:ℝ), W x*W x/(x:ℂ)‖ ≤ C*X^(-ω+4*η) := by
  obtain ⟨K,hK,HE⟩ := integrated_error hω hω' hRC hRH hη hη' hηω hd hd' h m horder
  refine ⟨‖invTau^2‖*K+1,by positivity,?_⟩
  intro κ X hk hk2 hx ρ T g W hcap
  have hx0 := zero_lt_one.trans_le hx
  have hr : 0<ρ := Real.rpow_pos_of_pos hx0 _
  have hr1 : ρ≤1 := Real.rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.mpr hd)
  have ht : 0<T := by dsimp [T]; positivity
  have hXT : X≤T := le_mul_of_one_le_left hx0.le (by linarith [Real.pi_gt_three])
  let M (u:ℝ) := mellin W (vert η u)
  let θ := theta η X κ ρ
  let Z := L η
  let A (r u:ℝ) := θ u*Z (T*r+u)
  let B (r v:ℝ) := θ v*Z (-T*r+v)
  let μ := volume.restrict (Ioi (0:ℝ))
  let G' := G η h (m+1)
  let w (u:ℝ) := ‖M u‖*(1+|u|)
  have hcontM : Continuous M := by
    apply continuous_iff_continuousAt.mpr
    intro u
    exact (CompactMellin.compact_mellin_regular _ (Window.radial_smooth hk hr).continuous _ _
      (Window.radial_support hk hr.le) (vert η u) (by simpa [vert] using hη)).2.continuousAt.comp
      (f:=vert η) (by unfold vert; fun_prop)
  have hθ : Continuous θ := ((continuous_iff_continuousAt.mpr fun _ => continuousAt_const_cpow
    (ofReal_ne_zero.mpr hx0.ne')).comp (f:=vert η) (by unfold vert; fun_prop)).mul hcontM
  have hZ := continuous_L hη hη' hRH
  obtain ⟨Kz,hKz,hc⟩ := L_growth hη hη' hRH
  let P (r:ℝ) := (X^η*Kz)*(1+T*|r|)
  have hnorm (u:ℝ) : ‖θ u‖=X^η*‖M u‖ := by
    change ‖(X:ℂ)^(vert η u)*M u‖=_
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx0]; simp [vert]
  have hpoint (r u:ℝ) : ‖θ u*Z (r+u)‖ ≤ (X^η*Kz)*(1+|r|)*w u := by
    rw [norm_mul,hnorm]
    have hr' := abs_add_le r u
    have hh : 1+|r+u| ≤ (1+|r|)*(1+|u|) := by nlinarith [mul_nonneg (abs_nonneg r) (abs_nonneg u)]
    calc _ ≤ (X^η*‖M u‖)*(Kz*((1+|r|)*(1+|u|))) := by
              apply mul_le_mul_of_nonneg_left ((hc _).trans (mul_le_mul_of_nonneg_left hh hKz.le)) (by positivity)
         _ = _ := by dsimp [w]; ring
  obtain ⟨_,_,Hi⟩ := Window.moving_moment (p:=1) (by norm_num) one_pos
  have hw : Integrable w := by
    have HI := (Hi hk hk2 hr hr1 hη (by linarith)).1
    simp only [Real.rpow_one] at HI
    exact HI
  have hm := line_integral_swap (μ:=μ) g A B w P (Detector.weight_integrable h (m+1)).aestronglyMeasurable.restrict
    ((hθ.comp continuous_snd).mul (hZ.comp (by fun_prop : Continuous fun p:ℝ×ℝ=>T*p.1+p.2))).measurable
    ((hθ.comp continuous_snd).mul (hZ.comp (by fun_prop : Continuous fun p:ℝ×ℝ=> -T*p.1+p.2))).measurable
    hw (fun u=>mul_nonneg (norm_nonneg _) (by positivity))
    (schwartz_growth_integrable (Detector.weightSch h (m+1)) (by positivity : 0≤X^η*Kz) ht.le).integrableOn
    (fun r=>by dsimp [P]; positivity)
    (fun r u => by simpa only [abs_mul,abs_of_pos ht] using hpoint (T*r) u)
    (fun r u => by simpa only [abs_mul,abs_neg,abs_of_pos ht] using hpoint (-T*r) u)
  let raw (q:ℝ×ℝ) := ∫ r in Ioi (0:ℝ), g r*(A r q.1*B r q.2)
  let modl (q:ℝ×ℝ) := M q.1*M q.2*G' (q.1+q.2)
  let err (q:ℝ×ℝ) := (X:ℂ)^(vert (2*η) (q.1+q.2))*M q.1*M q.2*
      (∫ r in Ioi (0:ℝ), g r*pairError η q.1 q.2 (T*r))
  have hraw (q:ℝ×ℝ) : raw q=err q+modl q := by
    obtain ⟨u,v⟩ := q
    have hd := D_block hη hη' hx0 hRH (m:=m+1) hh u v
    have eq (r:ℝ) : g r*(A r u*B r v) =
        (θ u*θ v)*(g r*(Z (T*r+u)*Z (-T*r+v))) := by dsimp [A,B]; ring
    change (∫ r in Ioi (0:ℝ), g r*(A r u*B r v))=_
    simp_rw [eq]
    rw [integral_const_mul]
    have e : vert η u + vert η v=vert (2*η) (u+v) := by unfold vert; push_cast; ring
    have eqθ : θ u*θ v=(M u*M v)*(X:ℂ)^(vert (2*η) (u+v)) := by
      change ((X:ℂ)^(vert η u)*M u)*((X:ℂ)^(vert η v)*M v)=_
      rw [←e,Complex.cpow_add _ _ (ofReal_ne_zero.mpr hx0.ne')]; ring
    rw [eqθ,mul_assoc,hd]
    dsimp only [err,modl,G']
    ring
  obtain ⟨hcG,hiG,Kg,hGb⟩ := model_line_bounds (by linarith : 0<2*η) (by linarith : 2*η<1)
    ((Detector.smooth_iter (Detector.smooth_seed h (m+1)) (m+1)).of_le (by simp))
    (Detector.supp_lobe h (m+1))
  have hMi : Integrable M := CompactMellin.compact_mellin_finite_verticalIntegrable _
    ((Window.radial_smooth hk hr).of_le (by simp)) _ _ (Window.radial_support hk hr.le) η hη
  have hmI : Integrable modl (volume.prod volume) := (hMi.mul_prod hMi).mul_bdd
    (hcG.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable (.of_forall fun q=>hGb (q.1+q.2))
  have hri : Integrable raw (volume.prod volume) := hm.1
  have hei : Integrable err (volume.prod volume) := (hri.sub hmI).congr (.of_forall fun q => by simp [hraw q])
  have he1 (r:ℝ) : g r*(line η X κ ρ (T*r)*line η X κ ρ (-(T*r))) =
      invTau^2*(g r*((∫u,A r u)*(∫v,B r v))) := by
    dsimp only [line,A,B,Z,θ,theta,L,vert]
    rw [neg_mul]
    ring
  have hbase : (∫ r in Ioi (0:ℝ),g r*(line η X κ ρ (T*r)*line η X κ ρ (-(T*r)))) =
      invTau^2*(∫ q, err q ∂volume.prod volume) + invTau^2*(∫ q, modl q ∂volume.prod volume) := by
    simp_rw [he1]; rw [integral_const_mul,hm.2]
    change invTau^2*(∫u:ℝ,∫v:ℝ,raw (u,v))=_
    rw [← integral_prod raw hri, show raw = (fun q => err q+modl q) from funext hraw,integral_add hei hmI,mul_add]
  have hmod := normalized_weight hh (by omega : 0 < m+1) hη (by linarith) hk hr hcap
  rw [hbase,integral_prod modl hmI]
  change ‖_*_+ invTau^2 * (∫u:ℝ,∫v:ℝ,M u*M v*G' (u+v)) - _‖ ≤ _
  change invTau^2*(∫u:ℝ,∫v:ℝ,M u*M v*G' (u+v)) = seriesCoeff h * (∫x in Ioi (0:ℝ), W x*W x/(x:ℂ)) at hmod
  rw [hmod,add_sub_cancel_right, norm_mul,integral_prod err hei]
  have HE' := HE κ X T hk hk2 hx hXT
  refine (mul_le_mul_of_nonneg_left HE' (norm_nonneg _)).trans ?_
  nlinarith only [Real.rpow_pos_of_pos hx0 (-ω+4*η)]

end
end GouFixed.Energy
