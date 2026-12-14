import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part020

section
namespace DiAdditiveResearch.Signed
open Complex DISoft DISoft.SR
open scoped UpperHalfPlane
noncomputable section

theorem continued_vector_strip {δ : ℝ} (hδ : 0 < δ) {s : ℂ}
    (hs : 1/2 + δ ≤ s.re) (hs' : s.re ≤ 3/2) {m : ℕ} (hm : 1 ≤ m) :
    ‖continuedVector m s‖ ≤ (144 * Real.pi * max (3/δ^2) (3/(2*δ))) * (m:ℝ)^2 := by
  let T := res Tc (lam s)
  let B := max (3/δ^2) (3/(2*δ))
  have hres : ‖s‖ * ‖T‖ ≤ B := by
    have hr := norm_res_Tc_le (lam_mem_slit (s:=s) (by linarith))
    exact (mul_le_mul_of_nonneg_left hr (norm_nonneg s)).trans
      ((show ‖s‖*(1 / slitDist (1/4) (s*(1-s))) = ‖s‖/slitDist (1/4) (s*(1-s)) by ring).le.trans
        (spectral_height_ratio hδ hs hs'))
  have hU := norm_PL2_single hm (w:=s+1) (by simp; linarith) (by simp; linarith)
  have hT := T.le_opNorm (PL2 m (s+1))
  have hpi := Real.pi_pos
  calc ‖continuedVector m s‖ = (4*Real.pi*(m:ℝ)*‖s‖) * ‖T (PL2 m (s+1))‖ := by
         unfold continuedVector
         simp only [norm_smul,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
           abs_of_pos hpi,Complex.norm_natCast]; rfl
       _ ≤ (4*Real.pi*(m:ℝ)*‖s‖) * (‖T‖*(36*(m:ℝ))) := by gcongr; exact hT.trans (mul_le_mul_of_nonneg_left hU (norm_nonneg _))
       _ = (144 * Real.pi * (m:ℝ)^2) * (‖s‖*‖T‖) := by ring
       _ ≤ (144 * Real.pi * (m:ℝ)^2) * B := mul_le_mul_of_nonneg_left hres (by positivity)
       _ = _ := by dsimp [B]; ring

theorem uniform_opposite_zeta_strip {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n → ∀ s : ℂ,
      1/2+δ ≤ s.re → s.re ≤ 3/2 →
      ‖continuedNegZeta m n s‖ ≤ C*((m:ℝ)^2*(n:ℝ)^3)*(1+|s.im|)^(1/2:ℝ) := by
  let B := 144*Real.pi*max (3/δ^2) (3/(2*δ))
  let U := ∑' j : ℕ, ((j+1:ℕ):ℝ)^(-2:ℝ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hU : 0 ≤ U := tsum_nonneg (fun _ => Real.rpow_nonneg (by positivity) _)
  obtain ⟨G,hG,hΓ⟩ := DISoft.A_inv_bound_sqrt
  refine ⟨G*(36*‖productPair‖*B + Real.pi*U),by positivity,?_⟩
  intro m n hm hn s hs hs'
  have hV : ‖continuedVector m s‖ ≤ B*(m:ℝ)^2 := continued_vector_strip hδ hs hs' hm
  have hW := norm_PL2_single hn (w:=s+2) (by simp; linarith) (by simp; linarith)
  let X := continuedVector m s
  let Y := PL2 n (s+2)
  have hp : ‖productPair X Y‖ ≤ (‖productPair‖*(B*(m:ℝ)^2))*(36*(n:ℝ)) :=
    ((productPair X).le_opNorm Y).trans (mul_le_mul
      ((productPair.le_opNorm X).trans (mul_le_mul_of_nonneg_left hV (norm_nonneg _)))
      hW (norm_nonneg _) (by positivity))
  have hmn : (m:ℝ)*n ≤ (m:ℝ)^2*(n:ℝ)^3 := by
    have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
    have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · simpa only [pow_one] using pow_le_pow_right₀ m1 (by decide : 1 ≤ 2)
    · simpa only [pow_one] using pow_le_pow_right₀ n1 (by decide : 1 ≤ 3)
  have hmain : ‖(n:ℂ)^2*productPair X Y‖ ≤
      (36*‖productPair‖*B)*((m:ℝ)^2*(n:ℝ)^3) := by
    rw [norm_mul,norm_pow,Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (n:ℝ)^2)).trans_eq (by ring)
  have hrem := opposite_remainder_mass (m:=m) (n:=n) (s:=s) (by linarith)
  have hr : ‖∑' c, oppRemTerm m (-(n:ℤ)) ((m:ℝ)*n) c s‖ ≤
      (Real.pi*U)*((m:ℝ)^2*(n:ℝ)^3) := hrem.trans (calc
      Real.pi*(m:ℝ)*n*U = (Real.pi*U)*((m:ℝ)*n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmn (by positivity))
  unfold continuedNegZeta
  rw [norm_mul]
  exact (mul_le_mul (hΓ s (by linarith) (by linarith)) (norm_sub_le_of_le hmain hr)
    (norm_nonneg _) (by positivity)).trans_eq (by ring)
end
end DiAdditiveResearch.Signed
end

section
/- These two estimates retain the constants in the Goldbach-Proofs
   DeshouillersIwaniec1982KuznetsovModulusSumOneSixth Perron argument. -/
open Complex MeasureTheory Finset Set AnalyticNumberTheory.DirichletSeries
open KloostermanPerron
namespace DiQuantifiedPerron
noncomputable section

def traceConstant (e B : ℝ) := 1 + (4*B*(1+1/e)^2)*(∫ t:ℝ,(1+|t|)^((1/2-e)-3/2))

theorem trace_increment_explicit {F:ℂ→ℂ} {a κ B:ℝ} (ha:0<a) (ha1:a≤1)
    (hk:0<κ) (hk1:κ<1/2) (hB:0≤B) (continuousF:Continuous (fun t:ℝ=>F ((a:ℂ)+t*I)))
    (growth:∀t:ℝ,‖F ((a:ℂ)+t*I)‖≤B*(1+|t|)^(1/2:ℝ)) :
    ∃ C:ℝ, C = 1 + (4*B*(1+1/a)^2)*(∫ t:ℝ,(1+|t|)^(κ-3/2)) ∧ 0<C ∧ ∀ x h:ℝ, 0<x → 0<h → h≤1 →
      ‖(∫t:ℝ,trace F a (x*Real.exp h) t) - ∫t:ℝ,trace F a x t‖ ≤ C*x^a*h^κ := by
  let J:=4*B*(1+1/a)^2
  let intg:=∫ t:ℝ,(1+|t|)^(κ-3/2)
  have Jn:0≤J:=by dsimp [J];positivity
  have In:0 ≤ intg:=integral_nonneg (fun _=>Real.rpow_nonneg (by positivity) _)
  refine ⟨1+J*intg,rfl,by positivity,?_⟩
  intro x h hx hh hh1
  let f (t:ℝ):=trace F a (x*Real.exp h) t - trace F a x t
  have bound (t:ℝ) : ‖f t‖ ≤ (x^a*(J*h^κ))*(1+|t|)^(κ-3/2) := by
    let s:ℂ:=(a:ℂ)+t*I
    have eq : f t=Complex.exp (s*(Real.log x:ℝ)) * (F s*(Complex.exp (s*(h:ℂ))-1)/s^2) := by
      dsimp only [f,trace,s]
      rw [Real.log_mul hx.ne' (Real.exp_pos _).ne',Real.log_exp,Complex.ofReal_add,mul_add,Complex.exp_add]
      ring
    rw [eq,norm_mul,Complex.norm_exp]
    have red : (s*(Real.log x:ℝ)).re=a*Real.log x := by simp [s,Complex.mul_re]
    rw [red,mul_comm a,←Real.rpow_def_of_pos hx]
    exact (mul_le_mul_of_nonneg_left (line_kernel_majorant ha ha1 hh hh1 hk hk1 hB t _ (growth t)) (Real.rpow_nonneg hx.le _)).trans_eq (by ring)
  rw [←integral_sub (trace_integrable ha hB continuousF growth _) (trace_integrable ha hB continuousF growth _)]
  change ‖∫t:ℝ,f t‖ ≤ _
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono_of_nonneg (ae_of_all _ (fun t=>norm_nonneg (f t)))
    ((integrable_power_height (by linarith : κ-3/2 < -1)).const_mul (x^a*(J*h^κ))) (ae_of_all _ bound)).trans
  rw [integral_const_mul]
  change _*intg≤_
  nlinarith only [mul_nonneg (Real.rpow_nonneg hx.le a) (Real.rpow_nonneg hh.le κ)]

theorem hard_one_sixth_explicit (v:ℕ→ℂ) (F:ℂ→ℂ)
    (absconv:LSeriesSummable v (2:ℂ))
    (holo:DifferentiableOn ℂ F {z:ℂ | 0<z.re ∧ z.re<3})
    (line:∀t:ℝ,F ((2:ℂ)+t*I)=LSeries v ((2:ℂ)+t*I))
    (ε:ℝ) (hε:0<ε) (B K : ℝ) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hg : ∀ z : ℂ, z.re ∈ Icc (min (ε/4) (1/8:ℝ)) 2 → ‖F z‖ ≤ B*(1+|z.im|)^(1/2:ℝ))
    (hv : ∀ n : ℕ, 1≤n → ‖v n‖ ≤ K*(n:ℝ)^(-1/2+min (ε/4) (1/8:ℝ))) :
    ∀ X:ℕ, 1≤X → ‖∑ n∈Finset.Icc 1 X,v n‖ ≤
      (traceConstant (min (ε/4) (1/8:ℝ)) B + 2*K)*(X:ℝ)^(1/6+ε) := by
  let e:=min (ε/4) (1/8:ℝ)
  let κ:=1/2-e
  have he:0<e:=lt_min (by positivity) (by norm_num)
  have he' : e≤ε/4:=min_le_left .. 
  have he1 : e≤1/8:=min_le_right ..
  have hk:0<κ:=by dsimp [κ];linarith
  have hk1:κ<1/2:=by dsimp [κ];linarith
  change ∀ z : ℂ, z.re ∈ Set.Icc e 2 → _ at hg
  change ∀ n : ℕ, 1≤n → ‖v n‖ ≤ K*(n:ℝ)^(-1/2+e) at hv
  have gf (t:ℝ):‖F ((e:ℂ)+t*I)‖≤B*(1+|t|)^(1/2:ℝ):=by
    simpa using hg ((e:ℂ)+t*I) (by simp;linarith)
  have hf:DifferentiableOn ℂ F {z:ℂ | z.re∈Set.Icc e 2}:=
    holo.mono (fun z hz=>⟨he.trans_le hz.1,hz.2.trans_lt (by norm_num)⟩)
  have cont:Continuous (fun t:ℝ=>F ((e:ℂ)+t*I)) :=
    hf.continuousOn.comp_continuous (by fun_prop) (fun _=>by simp;linarith)
  obtain ⟨C,hEq,hC,incr⟩:=trace_increment_explicit he (by linarith) hk hk1 hB cont gf
  have sd (x:ℝ) (hx:0<x): logWeightedSum v x = (∫t:ℝ,trace F e x t) / (2*Real.pi) := by
    apply logWeightedSum_eq_of_logPerronContinuation (a:=e) (b:=2) (C:=B) hx he (by linarith)
      absconv hf hB _ line (trace_integrable he hB cont gf x)
    intro z hz
    have z1:1≤1+|z.im|:=by linarith only [abs_nonneg z.im]
    have small : (1+|z.im|)^(1/2:ℝ)≤1+‖z‖ := by
      apply le_trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le z1 (by norm_num : (1/2:ℝ)≤1))
      linarith only [Complex.abs_im_le_norm z]
    exact (hg z hz).trans (mul_le_mul_of_nonneg_left small hB)
  have hcEq : C = traceConstant e B := hEq
  rw [← hcEq]
  intro X hX
  let x:ℝ:=X
  have xp:0<x:=Nat.cast_pos.mpr hX
  have x1:1≤x:=by change 1≤(X:ℝ); exact_mod_cast hX
  let h:=x^(-(1/3):ℝ)
  have hp:0<h:=Real.rpow_pos_of_pos xp _
  have h1:h≤1:=Real.rpow_le_one_of_one_le_of_nonpos x1 (by norm_num)
  let y:=x*Real.exp h
  have yp:0<y:=mul_pos xp (Real.exp_pos _)
  have yx:x≤y:=le_mul_of_one_le_right xp.le (Real.one_le_exp hp.le)
  have logr:Real.log (y/x)=h:=by dsimp only [y];rw [mul_div_cancel_left₀ _ xp.ne',Real.log_exp]
  have logdiff:‖logWeightedSum v y-logWeightedSum v x‖≤ C*x^e*h^κ := by
    rw [sd y yp,sd x xp,←sub_div,norm_div]
    have den:(1:ℝ)≤‖(2*Real.pi:ℂ)‖ := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos];norm_num;linarith only [Real.pi_gt_three]
    exact (div_le_self (norm_nonneg _) den).trans (incr x h xp hp h1)
  have rem:=norm_logWeightedSum_sub_sub_le v xp yx
  have floorx : ⌊x⌋₊=X := Nat.floor_natCast X
  rw [logr,floorx] at rem
  have unsmooth:‖coeffPartialSum v X * (h:ℂ)‖ ≤
      ‖logWeightedSum v y-logWeightedSum v x‖+
        (∑n∈Finset.Ioc X ⌊y⌋₊,‖v n‖)*h := by
    have nt:=norm_sub_le (logWeightedSum v y-logWeightedSum v x)
      (logWeightedSum v y-logWeightedSum v x-coeffPartialSum v X*(h:ℂ))
    rw [sub_sub_cancel] at nt
    exact nt.trans (add_le_add (le_refl _) rem)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at unsmooth
  have edge:=weil_smoothing_edge v e K (by linarith only [he1]) hK hv X hX
  change ∑n∈Finset.Ioc X ⌊y⌋₊,‖v n‖ ≤2*K*x^(1/6+e) at edge
  have geom : x^e*h^κ ≤ x^(1/6+ε)*h := by
    dsimp only [h]
    rw [←Real.rpow_mul xp.le,←Real.rpow_add xp,←Real.rpow_add xp]
    apply Real.rpow_le_rpow_of_exponent_le x1
    dsimp only [κ];linarith only [he',hε]
  have xe:=Real.rpow_le_rpow_of_exponent_le x1 (show (1/6:ℝ)+e≤1/6+ε by linarith only [he',hε])
  have main:=mul_le_mul_of_nonneg_left geom hC.le
  have ed:=mul_le_mul_of_nonneg_left xe (show 0≤2*K by positivity)
  change ‖coeffPartialSum v X‖≤(C+2*K)*x^(1/6+ε)
  apply (mul_le_mul_iff_left₀ hp).mp
  apply unsmooth.trans
  apply (add_le_add logdiff (mul_le_mul_of_nonneg_right (edge.trans ed) hp.le)).trans
  nlinarith only [main]
end
end DiQuantifiedPerron
end

section
namespace DiAdditiveResearch.Signed
open Real Complex DISoft Set MeasureTheory
noncomputable section

def modulusTerm (m : ℕ) (n : ℤ) : ℕ → ℂ
  | 0 => 0
  | c+1 => signedKl (c+1) m n

theorem signed_coefficient_bound {e : ℝ} (he : 0 < e) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (m : ℕ) (n : ℤ), 1 ≤ m → ∀ c : ℕ, 1 ≤ c →
    ‖modulusTerm m n c / (c:ℂ)‖ ≤ (K * Real.sqrt m) * (c:ℝ)^(-1/2+e) := by
  obtain ⟨K,hK,hτ⟩ := InverseCompletion.farey_divisors_card_le_rpow e he
  refine ⟨K,by linarith,?_⟩
  intro m n hm c hc
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0)
  let q := j+1
  have hq : 0 < (q:ℝ) := by dsimp [q]; positivity
  change ‖signedKl q m n / (q:ℂ)‖ ≤ _
  rw [norm_div,Complex.norm_natCast]
  have hw := (signed_weil q (by omega : 0 < m) n).trans (mul_le_mul_of_nonneg_right (hτ q hc) (by positivity))
  calc _ ≤ (K*(q:ℝ)^e*(Real.sqrt m * Real.sqrt q))/(q:ℝ) := div_le_div_of_nonneg_right hw hq.le
       _ = _ := by
         change _ = K*Real.sqrt m*(q:ℝ)^(-1/2+e)
         rw [show (-1/2+e:ℝ) = e+1/2-1 by ring,Real.rpow_sub hq,Real.rpow_add hq,
           Real.rpow_one,Real.sqrt_eq_rpow (q:ℝ)]
         ring

theorem opposite_perron_data {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    let v := fun c : ℕ => modulusTerm m (-(n:ℤ)) c / (c:ℂ)
    let F := fun w : ℂ => continuedNegZeta m n ((1+w)/2)
    LSeriesSummable v 2 ∧ DifferentiableOn ℂ F {z : ℂ | 0<z.re ∧ z.re<3} ∧
      ∀ t : ℝ, F ((2:ℂ)+t*I) = LSeries v ((2:ℂ)+t*I) := by
  dsimp only
  have series (w : ℂ) (hw : 1 < w.re) := DIHard.agrees_with_series (modulusTerm m (-(n:ℤ))) w
    ((signed_zeta_absolutely_summable (by omega : 0 < m) (-(n:ℤ)) (s:=(1+w)/2)
      (by rw [DIHard.mapped_re]; linarith)).of_norm)
  refine ⟨(series 2 (by norm_num)).1,?_,?_⟩
  · apply (continuedNegZeta_holomorphic hm hn).comp (by fun_prop)
    intro z hz
    change 1/2 < ((1+z)/2).re
    rw [DIHard.mapped_re]
    linarith only [hz.1]
  · intro t
    have hw : 1 < ((2:ℂ)+t*I).re := by simp
    rw [continuedNegZeta_agrees hm hn (by rw [DIHard.mapped_re]; linarith)]
    exact (series _ hw).2

theorem uniform_opposite_modulus_sum {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → ∀ X : ℕ, 1 ≤ X →
      ‖∑ c ∈ Finset.Icc 1 X, modulusTerm m (-(n:ℤ)) c / (c:ℂ)‖ ≤
        C*((m:ℝ)^2*(n:ℝ)^3)*(X:ℝ)^(1/6+ε) := by
  let e := min (ε/4) (1/8:ℝ)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  obtain ⟨B,hB,hstrip⟩ := uniform_opposite_zeta_strip (show 0 < e/2 by positivity)
  obtain ⟨K,hK,hval⟩ := signed_coefficient_bound he
  let J := (∫ t:ℝ,(1+|t|)^((1/2-e)-3/2))
  have hJ : 0 ≤ J := MeasureTheory.integral_nonneg (fun _ => Real.rpow_nonneg (by positivity) _)
  let D := 4*(1+1/e)^2*J
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨1+B*D+2*K,by positivity,?_⟩
  intro m n hm hn X hX
  let W := (m:ℝ)^2*(n:ℝ)^3
  have m1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have n3 : 1 ≤ (n:ℝ)^3 := one_le_pow₀ n1
  have m2 : 1 ≤ (m:ℝ)^2 := one_le_pow₀ m1
  have w1 : 1 ≤ W := one_le_mul_of_one_le_of_one_le m2 n3
  have hroot : Real.sqrt m ≤ W := by
    apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩ : Real.sqrt (m:ℝ) ≤ (m:ℝ)).trans
    · exact (by nlinarith [sq_nonneg ((m:ℝ)-1)] : (m:ℝ) ≤ (m:ℝ)^2).trans (le_mul_of_one_le_right (by positivity) n3)
    · nlinarith [sq_nonneg ((m:ℝ)-1)]
  obtain ⟨absconv,holo,line⟩ := opposite_perron_data hm hn
  have grow (w : ℂ) (hw : w.re ∈ Icc e 2) :
      ‖continuedNegZeta m n ((1+w)/2)‖ ≤ (B*W)*(1+|w.im|)^(1/2:ℝ) := by
    apply (hstrip m n hm hn _ (by rw [DIHard.mapped_re]; linarith only [hw.1])
      (by rw [DIHard.mapped_re]; linarith only [hw.2])).trans
    rw [DIHard.mapped_im,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hB (by positivity))
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    linarith only [abs_nonneg w.im]
  have coeff (c : ℕ) (hc : 1 ≤ c) := (hval m (-(n:ℤ)) hm c hc).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hroot hK) (Real.rpow_nonneg (by positivity : 0 ≤ (c:ℝ)) (-1/2+e)))
  have raw := DiQuantifiedPerron.hard_one_sixth_explicit _ _ absconv holo line ε hε
    (B*W) (K*W) (by positivity) (by positivity) grow coeff X hX
  apply raw.trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
  change 1+(4*(B*W)*(1+1/e)^2)*J + 2*(K*W) ≤ (1+B*D+2*K)*W
  dsimp only [D]
  linarith only [w1]
end
end DiAdditiveResearch.Signed
end
