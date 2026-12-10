import Conjectures.TwinPrimes.GouRatiosFixedShifts.Energy
import Conjectures.TwinPrimes.GouRatiosFixedShifts.SharpAssembly

open scoped Topology ComplexConjugate
open Complex Real Set MeasureTheory Filter Finset ArithmeticFunction
namespace GouFixed.Physical
noncomputable section

def band (X κ ρ : ℝ) := (range (⌊X*(κ*2^ρ)⌋₊+1)).filter (fun n:ℕ => X≤(n:ℝ))
def w (X κ ρ : ℝ) (n:ℕ) := vonMangoldt n / Real.sqrt X * Window.box κ ρ ((n:ℝ)/X)
def smooth (X κ ρ : ℝ) (h:ℕ) :=
  ∑ n ∈ band X κ ρ, if n+h∈band X κ ρ then
    vonMangoldt n*vonMangoldt (n+h)*Window.box κ ρ ((n:ℝ)/X)*Window.box κ ρ (((n+h:ℕ):ℝ)/X)
    else 0

lemma mem_band {X κ ρ : ℝ} {n:ℕ} (hx : 0≤X) (hk : 1≤κ) :
    n∈band X κ ρ ↔ X≤n ∧ (n:ℝ)≤X*(κ*2^ρ) := by
  have h0 : 0≤X*(κ*2^ρ) := by positivity
  simp only [band,mem_filter,Finset.mem_range,Nat.lt_succ_iff,Nat.le_floor_iff h0,and_comm]

lemma actual_polynomial {κ ρ X:ℝ} (hx:1≤X) (hk:1≤κ) (hr:0≤ρ) (t:ℝ) :
    Energy.actual X κ ρ (2*Real.pi*X*t) = polynomial (band X κ ρ) (w X κ ρ) X t := by
  have hx0 := zero_lt_one.trans_le hx
  unfold Energy.actual polynomial
  rw [tsum_eq_sum (s:=band X κ ρ)]
  · apply sum_congr rfl
    intro n hn
    have hn0 := hx0.trans_le ((mem_band hx0.le hk).mp hn).1
    have hn' : n≠0 := by exact_mod_cast hn0.ne'
    rw [ite_eq_right hn',Arithmetic.coeff,Window.radial,Real.sqrt_div (by positivity)]
    have e : -(vert (1/2) (2*Real.pi*X*t)) = (-(1/2):ℂ) + (-((2*Real.pi*X*t:ℝ):ℂ)*I) := by unfold vert; push_cast; ring
    have hnC : (n:ℂ)≠0 := by exact_mod_cast hn'
    rw [e, Complex.cpow_add _ _ hnC, Complex.cpow_neg]
    have hrp : (n:ℂ)^(1/2:ℂ) = (Real.sqrt (n:ℝ):ℂ) := by
      rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow hn0.le]; norm_num
    have hphase : (n:ℂ)^(-((2*Real.pi*X*t:ℝ):ℂ)*I) = character t (X*Real.log n) := by
      rw [Complex.cpow_def_of_ne_zero hnC, ←Complex.ofReal_natCast, ←Complex.ofReal_log hn0.le, character]
      congr 1; push_cast; ring
    rw [hrp,hphase]
    dsimp only [w]
    push_cast
    have hsq : (Real.sqrt (n:ℝ):ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hn0).ne'
    field_simp
  · intro n hn
    by_cases hn0:n=0
    · simp [hn0]
    rw [ite_eq_right hn0]
    have hout : (n:ℝ)/X ≤ 1 ∨ κ*2^ρ < (n:ℝ)/X := by
      rw [mem_band hx0.le hk] at hn
      by_cases hl : (n:ℝ)<X
      · exact .inl ((div_le_one hx0).mpr hl.le)
      · exact .inr ((lt_div_iff₀ hx0).mpr (by rw [mul_comm]; exact lt_of_not_ge (fun h=>hn ⟨le_of_not_gt hl,h⟩)))
    simp [Window.radial,Window.box_vanish (zero_le_one.trans hk) hr hout]

lemma polynomial_neg (s : Finset ℕ) (w : ℕ → ℝ) (X t : ℝ) :
    polynomial s w X (-t)=conj (polynomial s w X t) := by
  unfold polynomial
  rw [map_sum]
  apply sum_congr rfl
  intro n _
  rw [map_mul,Complex.conj_ofReal,character,character,← Complex.exp_conj]
  congr 2
  simp only [Complex.ofReal_neg]
  simp only [map_mul,map_neg,map_ofNat,Complex.conj_ofReal,Complex.conj_I]; ring

lemma physical_pair {κ ρ X : ℝ} (hx:1≤X) (hk:1≤κ) (hr:0≤ρ) {h : ℕ} (hh:0 < h) (m:ℕ)
    (hcap : κ*2^ρ≤1+1/(8*((h:ℝ)+1))) :
    let T := 2*Real.pi*X
    let g := Detector.weight h m
    (∫ t in Ioi (0:ℝ), g t*(Energy.actual X κ ρ (T*t)*Energy.actual X κ ρ (-(T*t)))) =
      ((smooth X κ ρ h : ℝ):ℂ)/(X:ℂ) := by
  intro T g
  let p (t:ℝ) := polynomial (band X κ ρ) (w X κ ρ) X t
  let f (t:ℝ) := Detector.timePacket h m t * (‖p t‖:ℂ)^2
  have hx0 := zero_lt_one.trans_le hx
  have hpow (t:ℝ) : Energy.actual X κ ρ (T*t)*Energy.actual X κ ρ (-(T*t)) = (‖p t‖:ℂ)^2 := by
    rw [show -(T*t) = T*(-t) by ring,actual_polynomial hx hk hr t,actual_polynomial hx hk hr (-t),
      polynomial_neg, Complex.mul_conj']
  have hc : Continuous p := by
    unfold p polynomial
    exact continuous_finsetSum _ (fun n _ => continuous_const.mul (by unfold character; fun_prop))
  have hnorm (t:ℝ) : ‖p t‖ ≤ ∑ n ∈ band X κ ρ, |w X κ ρ n| := by
    refine (norm_sum_le ..).trans ?_
    apply sum_le_sum
    intro n _; simp [character_norm]
  have hfi : Integrable f := by
    apply (Detector.timePacket h m).integrable.mul_bdd ((Complex.continuous_ofReal.comp hc.norm).pow 2).aestronglyMeasurable
      (c:=(∑ n ∈ band X κ ρ, |w X κ ρ n|)^2)
    exact .of_forall fun t => by simpa using pow_le_pow_left₀ (norm_nonneg _) (hnorm t) 2
  have he (t:ℝ) : g t*(Energy.actual X κ ρ (T*t)*Energy.actual X κ ρ (-(T*t)))=f t+f (-t) := by
    rw [hpow]; dsimp only [g,Detector.weight,f,p]; rw [polynomial_neg,Complex.norm_conj]; ring
  simp_rw [he]
  rw [integral_add hfi.integrableOn hfi.comp_neg.integrableOn, integral_comp_neg_Ioi,neg_zero,←compl_Ioi,
      integral_add_compl measurableSet_Ioi hfi]
  have H := weighted_lobe (band X κ ρ) (w X κ ρ) hh hx0 (fun n hn => by
    obtain ⟨hn1,hn2⟩ := (mem_band hx0.le hk).mp hn
    exact ⟨hn1,hn2.trans (mul_le_mul_of_nonneg_left hcap hx0.le)⟩)
    (Detector.timePacket h m) (Detector.timePacket h m).integrable (Detector.timePacket_fourier h m)
  rw [show (∫t:ℝ,f t)=_ from H]
  unfold smooth
  push_cast
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro n _
  split_ifs with h
  · dsimp [w]
    push_cast
    have hpow : (Real.sqrt X:ℂ)^2=(X:ℂ) := by exact_mod_cast Real.sq_sqrt hx0.le
    have hsq : (Real.sqrt X:ℂ)≠0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hx0).ne'
    rw [← hpow]
    ring
  · simp

theorem actual_bound {X κ ρ : ℝ} (hx:1≤X) (hk:1≤κ) (hk' : κ≤2) (hr:0≤ρ) (hr':ρ≤1) (t:ℝ) :
    ‖Energy.actual X κ ρ t‖ ≤ 20*X^2 := by
  let T := 2*Real.pi*X
  have hx0 := zero_lt_one.trans_le hx
  have ht : 0<T := by dsimp [T]; positivity
  have e := actual_polynomial hx hk hr (t/T)
  rw [show 2*Real.pi*X*(t/T)=t by change T*(t/T)=t; field_simp] at e
  rw [e]
  have h2 : (2:ℝ)^ρ ≤ 2 := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hr').trans_eq (Real.rpow_one 2)
  have hcap : κ*2^ρ ≤ 4 := (mul_le_mul hk' h2 (by positivity) (by norm_num)).trans_eq (by norm_num)
  have hs : 1 ≤ Real.sqrt X := by simpa using Real.sqrt_le_sqrt hx
  have hc : ((band X κ ρ).card:ℝ) ≤ 4*X+1 := by
    have H := Finset.card_filter_le (s:=range (⌊X*(κ*2^ρ)⌋₊+1)) (p:=fun n:ℕ=>X≤(n:ℝ))
    rw [Finset.card_range] at H
    have H' : ((band X κ ρ).card:ℝ) ≤ (⌊X*(κ*2^ρ)⌋₊:ℝ)+1 := by exact_mod_cast H
    nlinarith [Nat.floor_le (by positivity : 0≤X*(κ*2^ρ)),mul_le_mul_of_nonneg_left hcap hx0.le]
  have hp (n:ℕ) (hn:n∈band X κ ρ) : |w X κ ρ n|≤4*X := by
    have h := Window.box_bounds κ ρ ((n:ℝ)/X)
    have hw0 : 0≤w X κ ρ n := mul_nonneg (div_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _)) h.1
    rw [abs_of_nonneg hw0]
    change _*_ ≤ _
    calc _ ≤ vonMangoldt n / Real.sqrt X := mul_le_of_le_one_right (by positivity) h.2
         _ ≤ vonMangoldt n := div_le_self vonMangoldt_nonneg hs
         _ ≤ (n:ℝ) := vonMangoldt_le_log.trans (Real.log_le_self (Nat.cast_nonneg _))
         _ ≤ _ := ((mem_band hx0.le hk).mp hn).2.trans ((mul_le_mul_of_nonneg_left hcap hx0.le).trans_eq (mul_comm ..))
  refine (norm_sum_le ..).trans ?_
  calc _ ≤ ∑ _n ∈ band X κ ρ,4*X := sum_le_sum fun n hn=>by simpa [character_norm] using hp n hn
       _ = ((band X κ ρ).card:ℝ)*(4*X) := by simp
       _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hc (by positivity : 0≤4*X),
                              mul_nonneg hx0.le (sub_nonneg.mpr hx)]

private lemma weighted_pole {m h : ℕ} {d : ℝ} (hd:0≤d) (hd':d<1/2) :
    ∃ C:ℝ, 0<C ∧ ∀ κ X c:ℝ, 1≤κ → κ≤2 → 1≤X → X≤|c| →
    let ρ := X^(-d)
    (∫ r in Ioi (0:ℝ), ‖Detector.weight h (m+1) r‖*‖Energy.pole X κ ρ (c*r)‖) ≤
      C*X^(1-((m+2:ℕ):ℝ)/2) := by
  obtain ⟨D,hD,hg⟩ := Detector.timePacket_small h (m+1)
  obtain ⟨B,hB,H⟩ := Window.moving_moment (p:=((m+1:ℕ):ℝ)) (Nat.cast_nonneg _) one_pos
  refine ⟨2*D*B,by positivity,?_⟩
  intro κ X c hκ hκ2 hX hXc ρ
  have hx := zero_lt_one.trans_le hX
  have hc : 0 < |c| := hx.trans_le hXc
  have hc0 := abs_pos.mp hc
  have hr : 0<ρ := Real.rpow_pos_of_pos hx _
  have hr1 : ρ≤1 := Real.rpow_le_one_of_one_le_of_nonpos hX (neg_nonpos.mpr hd)
  let M (u:ℝ) := mellin (fun x=>(Window.radial κ ρ x:ℂ)) (vert (1/2) u)
  let f (u:ℝ) := ‖M u‖*(1+|u|)^(m+1)
  have HF := H hκ hκ2 hr hr1 (by norm_num : 0<(1/2:ℝ)) (by norm_num)
  simp only [Real.rpow_natCast] at HF
  have hfi : Integrable f := HF.1
  have hf0 (u:ℝ) : 0≤f u := by dsimp [f]; positivity
  let k := 2*D*X/|c|^(m+1)
  have hk : 0≤k := by dsimp [k]; positivity
  have hmaj : Integrable (fun r => k*f ((-c)*r)) := (hfi.comp_mul_left' (neg_ne_zero.mpr hc0)).const_mul k
  have hpoint (r:ℝ) : ‖Detector.weight h (m+1) r‖*‖Energy.pole X κ ρ (c*r)‖ ≤ k*f ((-c)*r) := by
    have hg' : ‖Detector.weight h (m+1) r‖ ≤ 2*D*|r|^(m+1) := by
      refine (norm_add_le ..).trans ?_
      have H := add_le_add (hg r) (hg (-r))
      rw [abs_neg] at H; linarith
    have hpr : ‖Energy.pole X κ ρ (c*r)‖ ≤ X*‖M (-c*r)‖ := by
      rw [Energy.pole,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx]
      simp only [vert,Complex.add_re,Complex.mul_I_re,Complex.ofReal_im,Complex.ofReal_re,neg_zero,add_zero]
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hX (by norm_num)) (norm_nonneg _)
    have he : |r|^(m+1) ≤ (1+|(-c)*r|)^(m+1)/|c|^(m+1) := by
      rw [le_div_iff₀ (pow_pos hc _), ← mul_pow,abs_mul,abs_neg,mul_comm |r|]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    calc _ ≤ (2*D*|r|^(m+1))*(X*‖M (-c*r)‖) := mul_le_mul hg' hpr (norm_nonneg _) (by positivity)
         _ ≤ (2*D*((1+|(-c)*r|)^(m+1)/|c|^(m+1)))*(X*‖M (-c*r)‖) := by gcongr
         _ = _ := by dsimp [k,f]; ring
  have hbound : (∫ r in Ioi (0:ℝ), ‖Detector.weight h (m+1) r‖*‖Energy.pole X κ ρ (c*r)‖) ≤
      ∫ r,k*f ((-c)*r) := by
    apply le_trans _ (setIntegral_le_integral (s:=Ioi (0:ℝ)) hmaj (.of_forall fun r=>mul_nonneg hk (hf0 _)))
    apply le_trans (le_abs_self _)
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le hmaj.integrableOn
    exact .of_forall fun r=>by rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]; exact hpoint r
  rw [integral_const_mul,Measure.integral_comp_mul_left,smul_eq_mul,abs_inv,abs_neg] at hbound
  have hm := HF.2
  change (∫u,f u) ≤ B*ρ^(-(((m+1:ℕ):ℝ)+1)) at hm
  have hcost : k*|c|⁻¹=(2*D*X)/|c|^(m+2) := by dsimp [k]; rw [pow_succ (n:=m+1)]; ring
  rw [←mul_assoc,hcost] at hbound
  refine hbound.trans ?_
  have hden : 2*D*X/|c|^(m+2) ≤ 2*D*X/X^(m+2) :=
    div_le_div_of_nonneg_left (by positivity) (pow_pos hx _) (pow_le_pow_left₀ hx.le hXc _)
  refine (mul_le_mul hden hm (integral_nonneg hf0) (by positivity)).trans ?_
  dsimp [ρ]
  rw [←Real.rpow_mul hx.le,← Real.rpow_natCast X (m+2)]
  have he : (-(d)*(-(((m+1:ℕ):ℝ)+1))) = d*((m+2:ℕ):ℝ) := by push_cast; ring
  rw [he]
  calc _ = 2*D*B*X^(1-((m+2:ℕ):ℝ)+d*((m+2:ℕ):ℝ)) := by
            rw [Real.rpow_add hx (1-_) _,Real.rpow_sub hx,Real.rpow_one]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX
          (by nlinarith [mul_le_mul_of_nonneg_right hd'.le (Nat.cast_nonneg (α:=ℝ) (m+2))])) (by positivity)

theorem pole_expense {η d:ℝ} (hη:0<η) (hη':η≤1/50) (hd:0≤d) (hd':d<1/2)
    (hRH : RiemannHypothesis) (h m:ℕ) (hm:8 ≤ m) :
    ∃ C:ℝ, 0<C ∧ ∀ κ X:ℝ, 1≤κ → κ≤2 → 1≤X →
    let ρ := X^(-d)
    let T := 2*Real.pi*X
    let g := Detector.weight h (m+1)
    ‖(∫r in Ioi (0:ℝ), g r*(Energy.actual X κ ρ (T*r)*Energy.actual X κ ρ (-(T*r)))) -
      (∫r in Ioi (0:ℝ), g r*(Energy.line η X κ ρ (T*r)*Energy.line η X κ ρ (-(T*r))))‖ ≤ C/X := by
  obtain ⟨K,hK,hE⟩ := weighted_pole (h:=h) (m:=m) hd hd'
  obtain ⟨D,hD,hM⟩ := Window.moving_decay 0
  refine ⟨(40+D)*K,by positivity,?_⟩
  intro κ X hκ hκ2 hX ρ T g
  have hx := zero_lt_one.trans_le hX
  have hr : 0<ρ := Real.rpow_pos_of_pos hx _
  have hr1 : ρ≤1 := Real.rpow_le_one_of_one_le_of_nonpos hX (neg_nonpos.mpr hd)
  have ht : 0<T := by dsimp [T]; positivity
  have htX : X≤T := le_mul_of_one_le_left hx.le (by linarith [Real.pi_gt_three])
  let P := Energy.actual X κ ρ
  let R := Energy.pole X κ ρ
  let N := Energy.line η X κ ρ
  have hp (t:ℝ) : ‖P t‖ ≤ 20*X^2 := actual_bound hX hκ hκ2 hr.le hr1 _
  have hR (t:ℝ) : ‖R t‖ ≤ D*X^2 := by
    have hd := hM hκ hκ2 hr.le hr1 (s:=vert (1/2) (-t)) (by simp [vert]) (by norm_num [vert])
    simp only [pow_zero,mul_one] at hd
    have hle : ‖mellin (fun x=>(Window.radial κ ρ x:ℂ)) (vert (1/2) (-t))‖ ≤ D :=
      hd.trans (div_le_self hD.le (by linarith [abs_nonneg (vert (1/2) (-t)).im]))
    change ‖(X:ℂ)^(vert (1/2) (-t))*_‖ ≤ _
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx]
    have hpow : X^(vert (1/2) (-t)).re≤X^2 := by
      rw [show (vert (1/2) (-t)).re=1/2 by norm_num [vert],←Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
    exact (mul_le_mul hpow hle (norm_nonneg _) (sq_nonneg _)).trans_eq (mul_comm ..)
  have hsplit (t:ℝ) : P t=R t+N t := Energy.split hη hη' hX hκ hr hRH t
  have hN (t:ℝ) : ‖N t‖ ≤ (20+D)*X^2 := by
    have eq := sub_eq_of_eq_add' (hsplit t)
    rw [←eq]
    exact (norm_sub_le ..).trans ((add_le_add (hp _) (hR _)).trans_eq (by ring))
  have hPc : Continuous P := by
    have e (t:ℝ) : P t = polynomial (band X κ ρ) (w X κ ρ) X (t/T) := by
      have he := actual_polynomial hX hκ hr.le (t/T)
      rwa [show 2*Real.pi*X*(t/T)=t by change T*(t/T)=t; field_simp] at he
    simp_rw [show P = _ from funext e]
    unfold polynomial
    exact continuous_finsetSum _ (fun n _ => continuous_const.mul (by unfold character; fun_prop))
  have hRc : Continuous R := by
    apply Continuous.mul
    · exact (continuous_iff_continuousAt.mpr fun _=>continuousAt_const_cpow (ofReal_ne_zero.mpr hx.ne')).comp
        (f:=fun t:ℝ => vert (1/2) (-t)) (by unfold vert; fun_prop)
    · apply continuous_iff_continuousAt.mpr
      intro t
      exact (CompactMellin.compact_mellin_regular _ (Window.radial_smooth hκ hr).continuous _ _
        (Window.radial_support hκ hr.le) (vert (1/2) (-t)) (by norm_num [vert])).2.continuousAt.comp
        (f:=fun r:ℝ => vert (1/2) (-r)) (by unfold vert; fun_prop)
  have hNc : Continuous N := by
    have he : N=fun t => P t-R t := funext fun t => (sub_eq_of_eq_add' (hsplit t)).symm
    rw [he]; exact hPc.sub hRc
  have hg := Detector.weight_integrable h (m+1)
  have prodI (V:ℝ→ℂ) (hc:Continuous V) (b:ℝ) (hb:0≤b) (hv:∀r,‖V r‖≤b) :
      IntegrableOn (fun r:ℝ => g r*(V (T*r)*V (-(T*r)))) (Ioi 0) := by
    refine (hg.mul_bdd ((hc.comp (f:=fun r:ℝ=>T*r) (by fun_prop)).mul
      (hc.comp (f:=fun r:ℝ=> -(T*r)) (by fun_prop))).aestronglyMeasurable (c:=b^2) ?_).integrableOn
    exact .of_forall fun r => by change ‖V (T*r)*V (-(T*r))‖ ≤ _; rw [norm_mul,pow_two]; exact mul_le_mul (hv _) (hv _) (norm_nonneg _) hb
  let a := 20*X^2
  let b := (20+D)*X^2
  let term (c r : ℝ) := ‖g r‖*‖R (c*r)‖
  have hterm (c:ℝ) : IntegrableOn (term c) (Ioi 0) := by
    refine (hg.norm.mul_bdd (c:=D*X^2) (hRc.comp (f:=fun r:ℝ=>c*r) (by fun_prop)).norm.aestronglyMeasurable ?_).integrableOn
    exact .of_forall fun r=>by change ‖‖R (c*r)‖‖ ≤ _; rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hR _
  have hh (r:ℝ) : ‖g r*(P (T*r)*P (-(T*r)))-g r*(N (T*r)*N (-(T*r)))‖ ≤
      a*term T r+b*term (-T) r := by
    have he : g r*(P (T*r)*P (-(T*r)))-g r*(N (T*r)*N (-(T*r))) =
      (g r*R (T*r))*P (-(T*r))+(g r*R (-(T*r)))*N (T*r) := by rw [hsplit (T*r),hsplit (-(T*r))]; ring
    rw [he]
    refine (norm_add_le ..).trans ?_
    simp only [norm_mul]
    have h1 := mul_le_mul_of_nonneg_left (hp (-(T*r))) (mul_nonneg (norm_nonneg (g r)) (norm_nonneg (R (T*r))))
    have h2 := mul_le_mul_of_nonneg_left (hN (T*r)) (mul_nonneg (norm_nonneg (g r)) (norm_nonneg (R (-(T*r)))))
    dsimp [a,b,term]; rw [neg_mul]; nlinarith only [h1,h2]
  change ‖(∫r in Ioi (0:ℝ), g r*(P (T*r)*P (-(T*r))))-
      (∫r in Ioi (0:ℝ), g r*(N (T*r)*N (-(T*r))))‖ ≤ _
  rw [←integral_sub (prodI P hPc a (by dsimp [a]; positivity) hp)
    (prodI N hNc b (by dsimp [b]; positivity) hN)]
  refine (norm_integral_le_of_norm_le ((hterm T).const_mul a |>.add ((hterm (-T)).const_mul b)) (.of_forall hh)).trans ?_
  change (∫r in Ioi (0:ℝ), a*term T r+b*term (-T) r) ≤ _
  rw [integral_add ((hterm T).const_mul a) ((hterm (-T)).const_mul b),integral_const_mul,integral_const_mul]
  have h1 := hE κ X T hκ hκ2 hX (by simpa [abs_of_pos ht] using htX)
  have h2 := hE κ X (-T) hκ hκ2 hX (by simpa [abs_of_pos ht] using htX)
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 (by dsimp [a]; positivity))
    (mul_le_mul_of_nonneg_left h2 (by dsimp [b]; positivity))).trans ?_
  have hexp : 2+(1-((m+2:ℕ):ℝ)/2) ≤ -1 := by
    push_cast
    have hmR : (8:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  calc _ = ((40+D)*K)*X^(2+(1-((m+2:ℕ):ℝ)/2)) := by dsimp [a,b]; rw [Real.rpow_add hx,Real.rpow_two]; ring
       _ ≤ ((40+D)*K)*X^(-1:ℝ) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX hexp) (by positivity)
       _ = _ := by rw [Real.rpow_neg_one,div_eq_mul_inv]

def sing (h : ℕ) : ℝ := (2:ℝ)*(∏' p:ℕ, if Nat.Prime p ∧ 2<p then 1-1/((p:ℝ)-1)^2 else 1) *
  ∏ p ∈ h.primeFactors.filter (fun p=>2<p), ((p:ℝ)-1)/((p:ℝ)-2)

private theorem smooth_asymptotic {ω η : ℝ} (hω : 0<ω) (hω' : ω≤1/2)
    (hRC : GouLegendre.RC ω) (hRH : RiemannHypothesis) (hη : 0<η) (hη' : η≤1/50)
    (hηω : η<ω) {h : ℕ} (hh : 0 < h) (he : Even h) :
    ∃ C : ℝ, 0<C ∧ ∀ X κ:ℝ, 1≤X → 1≤κ → κ≤2 →
      let ρ := X^(-(ω-η))
      (2:ℝ)^ρ≤κ → κ*2^ρ≤1+1/(8*((h:ℝ)+1)) →
      |smooth X κ ρ h - sing h*(κ*X-X)| ≤ C*X^(1-ω+4*η) := by
  let d := ω-η
  have hd : 0≤d := sub_nonneg.mpr hηω.le
  have hd' : d<1/2 := by dsimp [d]; linarith
  obtain ⟨j,hj⟩ := choose_order (ω:=ω) hd'
  let m := j+8
  have horder : d*(2*(m+2:ℕ)+4)-(m+2:ℕ) ≤ -ω := by
    dsimp [m]; push_cast at hj ⊢; linarith
  obtain ⟨K,hK,H⟩ := Energy.line_energy hω hω' hRC hRH hη hη' hηω hd hd' hh horder
  obtain ⟨B,hB,hP⟩ := pole_expense hη hη' hd hd' hRH h m (by dsimp [m]; omega)
  refine ⟨K+B+2*|sing h|,by positivity,?_⟩
  intro X κ hx hk hk2 ρ hwin hcap
  have hx0 := zero_lt_one.trans_le hx
  have hr : 0<ρ := Real.rpow_pos_of_pos hx0 _
  have hr1 : ρ≤1 := Real.rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.mpr hd)
  let a := smooth X κ ρ h
  let s := sing h
  let A := Window.area κ ρ
  have hphys := physical_pair hx hk hr.le hh (m+1) hcap
  have hh₁ := H κ X hk hk2 hx hcap
  have hh₂ := hP κ X hk hk2 hx
  let z := ∫ r in Ioi (0:ℝ),Detector.weight h (m+1) r *
    (Energy.line η X κ ρ (2*Real.pi*X*r)*Energy.line η X κ ρ (-(2*Real.pi*X*r)))
  have hcoeff : seriesCoeff h = (s:ℂ) := by simp only [seriesCoeff,hh,he,and_self,ite_true]; rfl
  change ‖z-seriesCoeff h* _‖ ≤ _ at hh₁
  rw [hcoeff,Window.area_complex] at hh₁
  change ‖(_ : ℂ) - z‖ ≤ _ at hh₂
  rw [hphys] at hh₂
  have hn : |a / X - s*A| ≤ B/X + K*X^(-ω+4*η) := by
    have ht : ‖(a:ℂ)/X-(s:ℂ)*A‖ ≤ ‖(a:ℂ)/X-z‖ + ‖z-(s:ℂ)*A‖ := by simpa only [dist_eq_norm] using dist_triangle ((a:ℂ)/X) z ((s:ℂ)*A)
    have hh := ht.trans (add_le_add hh₂ hh₁)
    rwa [← Complex.ofReal_div, ← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hh
  have harea : |A-(κ-1)| ≤ 2*ρ := Window.area_error hk hk2 hr hr1 hwin
  have hdiff : a-s*(κ*X-X) = X*(a/X-s*A)+s*X*(A-(κ-1)) := by field_simp; ring
  change |a-s*(κ*X-X)| ≤ _
  rw [hdiff]
  have h1 : X^ (1-ω+4*η)=X*X^(-ω+4*η) := by rw [show 1-ω+4*η=1+(-ω+4*η) by ring,Real.rpow_add hx0,Real.rpow_one]
  have h2 : X*ρ ≤ X^(1-ω+4*η) := by
    rw [h1]; exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by linarith : -(ω-η)≤ -ω+4*η)) hx0.le
  have hbig := Real.one_le_rpow hx (by linarith : 0≤1-ω+4*η)
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos hx0]
  have hB' : X*(B/X)=B := by field_simp
  have he1 := mul_le_mul_of_nonneg_left hn hx0.le
  have he2 := mul_le_mul_of_nonneg_left harea (mul_nonneg (abs_nonneg s) hx0.le)
  have he3 := mul_le_mul_of_nonneg_left h2 (show 0≤2*|s| by positivity)
  change _ ≤ (K+B+2*|s|)*X^(1-ω+4*η)
  rw [h1] at he3 hbig ⊢
  nlinarith only [he1,he2,he3,hB',mul_le_mul_of_nonneg_left hbig hB.le]

private def slice (u v : ℝ) := range (⌊v⌋₊+1) \ range (⌊u⌋₊+1)

private lemma slice_mem {u v:ℝ} {n:ℕ} (hu:0≤u) (hv:0≤v) :
    n∈slice u v ↔ u<(n:ℝ) ∧ (n:ℝ)≤v := by
  simp only [slice,Finset.mem_sdiff,Finset.mem_range,Nat.lt_succ_iff,not_le,Nat.floor_lt hu,Nat.le_floor_iff hv,and_comm]

private lemma slice_sum (h : ℕ) {u v : ℝ} (huv : u≤v) :
    ∑ n ∈ slice u v, vonMangoldt n*vonMangoldt (n+h) = count h v-count h u := by
  apply eq_sub_of_add_eq
  exact sum_sdiff (range_mono (Nat.succ_le_succ (Nat.floor_mono huv)))

private lemma count_diff_le (h : ℕ) {u v N : ℝ} (hu : 1≤u) (huv : u≤v) (hvN : v+h≤N) :
    count h v-count h u ≤ (v-u+1)*(Real.log N)^2 := by
  rw [←slice_sum h huv]
  have hcard : ((slice u v).card : ℝ) ≤ v-u+1 := by
    have h := Nat.floor_mono huv
    rw [slice,card_sdiff_of_subset (range_mono (Nat.succ_le_succ h)),card_range,card_range,Nat.cast_sub (by omega)]
    push_cast
    linarith [Nat.floor_le (zero_le_one.trans (hu.trans huv)),Nat.lt_floor_add_one u]
  calc _ ≤ ∑ _n ∈ slice u v, (Real.log N)^2 := by
             apply sum_le_sum
             intro n hn
             obtain ⟨hn1,hn2⟩ := (slice_mem (zero_le_one.trans hu) (zero_le_one.trans (hu.trans huv))).mp hn
             have nh : ((n+h:ℕ):ℝ) ≤ N := by push_cast; linarith
             have hn' : (n:ℝ)≤N := by linarith [Nat.cast_nonneg (α:=ℝ) h]
             have hn0 : 0<(n:ℝ) := by linarith
             have hL := (vonMangoldt_le_log (n:=n)).trans (Real.log_le_log hn0 hn')
             have hR := (vonMangoldt_le_log (n:=n+h)).trans (Real.log_le_log (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) h]) nh)
             rw [pow_two]; exact mul_le_mul hL hR vonMangoldt_nonneg (vonMangoldt_nonneg.trans hL)
       _ ≤ _ := by simp only [sum_const,nsmul_eq_mul]; gcongr

private lemma smooth_between {X κ ρ:ℝ} (hx:1≤X) (hk:1≤κ) (hr:0≤ρ) (h:ℕ)
    (hov : X*2^ρ≤κ*X-h) :
    count h (κ*X-h)-count h (X*2^ρ) ≤ smooth X κ ρ h ∧
      smooth X κ ρ h ≤ count h (κ*2^ρ*X)-count h X := by
  let b := κ*2^ρ
  have hx0 := zero_lt_one.trans_le hx
  have h2 : 1≤(2:ℝ)^ρ := Real.one_le_rpow (by norm_num) hr
  have hXb := le_mul_of_one_le_left hx0.le (one_le_mul_of_one_le_of_one_le hk h2)
  have hX2 := le_mul_of_one_le_right hx0.le h2
  let f (n:ℕ) := if n+h∈band X κ ρ then
    vonMangoldt n*vonMangoldt (n+h)*Window.box κ ρ ((n:ℝ)/X)*Window.box κ ρ (((n+h:ℕ):ℝ)/X)
    else 0
  have fnn (n:ℕ) : 0≤f n := by dsimp only [f]; split_ifs <;> first | exact le_rfl |
    exact mul_nonneg (mul_nonneg (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg) (Window.box_bounds ..).1) (Window.box_bounds ..).1
  have hsmall {n:ℕ} (hn:n∈slice (X*2^ρ) (κ*X-h)) :
      n∈band X κ ρ ∧ n+h∈band X κ ρ ∧ Window.box κ ρ ((n:ℝ)/X)=1 ∧ Window.box κ ρ (((n+h:ℕ):ℝ)/X)=1 := by
    obtain ⟨hlo,hhi⟩ := (slice_mem (hx0.le.trans hX2) ((hx0.le.trans hX2).trans hov)).mp hn
    have hl : X≤n := hX2.trans hlo.le
    have htop : κ*X ≤ X*(κ*2^ρ) := by nlinarith [mul_nonneg (mul_nonneg (zero_le_one.trans hk) hx0.le) (sub_nonneg.mpr h2)]
    have hn' : ((n+h:ℕ):ℝ) ≤ κ*X := by push_cast; linarith
    have hpos : (n:ℝ) ≤ ((n+h:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right n h
    refine ⟨(mem_band hx0.le hk).mpr ⟨hl,hpos.trans (hn'.trans htop)⟩,
      (mem_band hx0.le hk).mpr ⟨hl.trans hpos,hn'.trans htop⟩, ?_, ?_⟩
    · exact Window.box_plateau (zero_le_one.trans hk) hr ((lt_div_iff₀ hx0).mpr (by linarith))
        ((div_le_iff₀ hx0).mpr (hpos.trans hn'))
    · exact Window.box_plateau (zero_le_one.trans hk) hr ((lt_div_iff₀ hx0).mpr (by linarith))
        ((div_le_iff₀ hx0).mpr hn')
  constructor
  · rw [← slice_sum h hov]
    change _ ≤ ∑ n ∈ band X κ ρ, f n
    calc _ = ∑ n ∈ slice (X*2^ρ) (κ*X-h), f n := by
               apply sum_congr rfl
               intro n hn
               have H := hsmall hn
               simp only [f,H.2.1,ite_true,H.2.2.1,H.2.2.2,mul_one]
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun _ hn=>(hsmall hn).1) (fun n _ _=>fnn n)
  · rw [← slice_sum h hXb]
    have Hsub : (band X κ ρ).filter (fun n:ℕ=>X<(n:ℝ)) ⊆ slice X (κ*2^ρ*X) := by
      intro n hn
      obtain ⟨hb,hl⟩ := mem_filter.mp hn
      exact (slice_mem hx0.le (hx0.le.trans hXb)).mpr ⟨hl,((mem_band hx0.le hk).mp hb).2.trans_eq (mul_comm ..)⟩
    calc smooth X κ ρ h = ∑ n ∈ (band X κ ρ).filter (fun n:ℕ=>X<(n:ℝ)), f n := by
           rw [Finset.sum_filter]
           apply sum_congr rfl
           intro n _
           by_cases hn : X<(n:ℝ)
           · simp only [hn,ite_true]; rfl
           · have hdiv := (div_le_one hx0).mpr (le_of_not_gt hn)
             simp [f,hn,Window.box_vanish (zero_le_one.trans hk) hr (Or.inl hdiv)]
         _ ≤ ∑ n ∈ (band X κ ρ).filter (fun n:ℕ=>X<(n:ℝ)), vonMangoldt n*vonMangoldt (n+h) := by
           apply sum_le_sum
           intro n _
           dsimp [f]; split_ifs
           · have hp : 0≤vonMangoldt n*vonMangoldt (n+h) := mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
             exact (mul_le_of_le_one_right (mul_nonneg hp (Window.box_bounds ..).1) (Window.box_bounds ..).2).trans (mul_le_of_le_one_right hp (Window.box_bounds ..).2)
           · exact mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg Hsub (fun n _ _=>mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)

set_option maxHeartbeats 1500000 in
theorem even_shift {ω : ℝ} (hω : 0<ω) (hω' : ω≤1/2) (hRC : GouLegendre.RC ω)
    (hRH : RiemannHypothesis) {h:ℕ} (hh:0 < h) (he:Even h) {ε:ℝ} (hε:0<ε) :
    ∃ C X₀ : ℝ, 0<C ∧ 2≤X₀ ∧ ∀ X, X₀≤X → |count h X-X*sing h| ≤ C*X^(1-ω+ε) := by
  let η := min (1/100:ℝ) (min (ε/8) (ω/4))
  have hη : 0<η := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have heta1 : η≤1/50 := (min_le_left ..).trans (by norm_num)
  have heta2 : η≤ε/8 := (min_le_right ..).trans (min_le_left ..)
  have heta3 : η≤ω/4 := (min_le_right ..).trans (min_le_right ..)
  let d := ω-η
  have hd : 0<d := by dsimp [d]; linarith
  have hd1 : d<1 := by dsimp [d]; linarith
  let w : ℝ := 1/(8*((h:ℝ)+1))
  let κ := 1+w/4
  have hw : 0<w := by dsimp [w]; positivity
  have hw1 : w≤1 := by dsimp [w]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α:=ℝ) h]
  have hk : 1<κ := by dsimp [κ]; linarith
  have hk2 : κ≤2 := by dsimp [κ]; linarith
  have hk0 := zero_lt_one.trans hk
  obtain ⟨K,hK,H⟩ := smooth_asymptotic hω hω' hRC hRH hη heta1 (by linarith) hh he
  let A := K+4*((h:ℝ)+4)
  have hA : 0<A := by dsimp [A]; positivity
  have hρ : ∀ᶠ X:ℝ in atTop, X^(-d)<w/8 := (tendsto_rpow_neg_atTop hd).eventually_lt_const (by linarith)
  have hlog := (isLittleO_log_rpow_rpow_atTop 2 hη).bound zero_lt_one
  have hlarge : ∀ᶠ X:ℝ in atTop,
      |count h (κ*X)-count h X-sing h*(κ*X-X)| ≤ A*X^(1-ω+ε) := by
    filter_upwards [eventually_ge_atTop (5:ℝ), eventually_ge_atTop (h:ℝ),
      eventually_ge_atTop (8*(h:ℝ)/w),hρ,hlog] with X hX5 hXh hXw hρX hlogX
    have hx : 1≤X := by linarith
    have hx0 := zero_lt_one.trans_le hx
    let ρ := X^(-d)
    have hr : 0<ρ := Real.rpow_pos_of_pos hx0 _
    have hr1 : ρ≤1 := Real.rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.mpr hd.le)
    have hρs : ρ≤w/8 := hρX.le
    have hR := Window.two_pow_le_one_add hr.le hr1
    have h2 := Real.one_le_rpow (by norm_num : (1:ℝ)≤2) hr.le
    have hcap : κ*2^ρ ≤ 1+w := by
      have h₁ := mul_le_mul_of_nonneg_left hR hk0.le
      have h₂ := mul_le_mul_of_nonneg_right hk2 hr.le
      dsimp only [κ] at *
      nlinarith only [h₁,h₂,hρs]
    have hwin : (2:ℝ)^ρ≤κ := by dsimp [κ]; linarith
    have hov : X*2^ρ≤κ*X-h := by
      have hlow := (div_le_iff₀ hw).mp hXw
      have hhigh := mul_le_mul_of_nonneg_left (hR.trans (add_le_add (le_refl 1) hρs)) hx0.le
      dsimp [κ]; nlinarith
    have hb := smooth_between hx hk.le hr.le h hov
    have hmain := H X κ hx hk.le hk2 hwin hcap
    have hkX : X≤κ*X := le_mul_of_one_le_left hx0.le hk.le
    have hXX := le_mul_of_one_le_right hx0.le h2
    have htop : κ*2^ρ*X+h ≤ 5*X := by
      have H1 : (2:ℝ)^ρ≤2 := by linarith
      have hh := mul_le_mul hk2 H1 (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) ρ) (by norm_num : (0:ℝ)≤2)
      nlinarith [mul_le_mul_of_nonneg_right hh hx0.le]
    have hKX : κ*X≤κ*2^ρ*X := by
      nlinarith [mul_nonneg (mul_nonneg hk0.le hx0.le) (sub_nonneg.mpr h2)]
    have h1 := count_diff_le h hx hXX (show X*2^ρ+h≤5*X by
      nlinarith [mul_le_mul_of_nonneg_right (by linarith : (2:ℝ)^ρ≤2) hx0.le])
    have h2' := count_diff_le h (hx.trans (hXX.trans hov)) (show κ*X-h≤κ*X by linarith [Nat.cast_nonneg (α:=ℝ) h])
      (show κ*X+h≤5*X by linarith)
    have h3 := count_diff_le h (hx.trans hkX) hKX htop
    have hlogpos : 0≤Real.log X := Real.log_nonneg hx
    have hln : Real.log (5*X)≤2*Real.log X := by
      rw [Real.log_mul (by norm_num) hx0.ne']
      linarith [Real.log_le_log (by norm_num : (0:ℝ)<5) hX5]
    have hln0 : 0≤Real.log (5*X) := Real.log_nonneg (by linarith)
    have hsq : (Real.log (5*X))^2 ≤ 4*X^η := by
      simp only [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log X)),
        abs_of_nonneg (Real.rpow_nonneg hx0.le η), one_mul] at hlogX
      nlinarith [pow_le_pow_left₀ hln0 hln 2]
    let M := (Real.log (5*X))^2
    have cost₁ : X*2^ρ-X+1 ≤ X*ρ+1 := by nlinarith [mul_le_mul_of_nonneg_left hR hx0.le]
    have cost₂ : κ*2^ρ*X-κ*X+1 ≤ 2*X*ρ+1 := by
      nlinarith [mul_le_mul_of_nonneg_left hR (mul_nonneg hk0.le hx0.le),
        mul_le_mul_of_nonneg_right hk2 (mul_nonneg hx0.le hr.le)]
    have hdiff : |count h (κ*X)-count h X - smooth X κ ρ h| ≤ (2*X*ρ+h+2)*M := by
      rw [abs_le]
      constructor
      · nlinarith only [hb.2,h3,mul_le_mul_of_nonneg_right cost₂ (sq_nonneg (Real.log (5*X))),
          mul_nonneg (by positivity : 0≤(h:ℝ)+1) (sq_nonneg (Real.log (5*X)))]
      · nlinarith only [hb.1,h1,h2',mul_le_mul_of_nonneg_right cost₁ (sq_nonneg (Real.log (5*X))),
          mul_nonneg (mul_nonneg hx0.le hr.le) (sq_nonneg (Real.log (5*X)))]
    have hXρ : X*ρ = X^(1-d) := by rw [Real.rpow_sub hx0,Real.rpow_one]; dsimp [ρ]; rw [Real.rpow_neg hx0.le,div_eq_mul_inv]
    have hXρ1 : 1≤X*ρ := hXρ ▸ Real.one_le_rpow hx (by linarith)
    have hmul : 2*X*ρ+h+2 ≤ ((h:ℝ)+4)*(X*ρ) := by
      nlinarith [mul_le_mul_of_nonneg_left hXρ1 (show 0≤(h:ℝ)+2 by positivity)]
    have hedge : (2*X*ρ+h+2)*M ≤ 4*((h:ℝ)+4)*X^(1-ω+ε) := by
      calc _ ≤ (((h:ℝ)+4)*(X*ρ))*(4*X^η) := mul_le_mul hmul hsq (sq_nonneg _) (by positivity)
           _ = 4*((h:ℝ)+4)*X^(1-d+η) := by rw [Real.rpow_add hx0 (1-d) η,hXρ]; ring
           _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by dsimp [d]; linarith)) (by positivity)
    have hs : |smooth X κ ρ h - sing h*(κ*X-X)| ≤ K*X^(1-ω+ε) :=
      hmain.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) hK.le)
    have H := abs_sub_le (count h (κ*X)-count h X) (smooth X κ ρ h) (sing h*(κ*X-X))
    refine H.trans ((add_le_add (hdiff.trans hedge) hs).trans_eq ?_)
    dsimp [A]; ring
  obtain ⟨U,hU⟩ := eventually_atTop.mp hlarge
  exact sharp_of_shell_bound h (sing h) κ (1-ω+ε) hk (by linarith) hU

end
end GouFixed.Physical
