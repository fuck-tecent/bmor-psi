import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYPrincipalAngular
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYRaySiegelFamily
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYPolynomialSmallWindow

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

namespace MaynardHeckeBoundary

open NumberField Complex CMGold MaynardIdealAnalytic

private theorem real_sample_near {Y τ t : ℝ} {F : ℂ → ℂ}
    (hY : 1296 < Y) (hτ : 1 ≤ τ) (hτ' : τ ≤ 2)
    (hd : ∀ s : ℂ, 1 ≤ s.re → DifferentiableAt ℂ F s)
    (hder : ∀ s : ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv F s‖ ≤ Y)
    (hl : 1/Y ≤ ‖F 1‖)
    (hnear : ‖(τ:ℂ)+2*I*t-1‖ ≤ 1/(4*Y^2)) :
    6/(Y^4)^8 ≤ ‖F ((τ:ℂ)+I*t)‖ := by
  have hY0 : 0 < Y := by linarith only [hY]
  have hY1 : 1 ≤ Y := by linarith only [hY]
  let S := {s : ℂ | 1 ≤ s.re} ∩ Metric.closedBall 0 (4*(|t|+2)-2)
  have hconv : Convex ℝ S := (convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
  have h1 : (1:ℂ) ∈ S := by
    refine ⟨by simp, ?_⟩
    rw [Metric.mem_closedBall,dist_zero_right,norm_one]
    linarith [abs_nonneg t]
  have hmem : (τ:ℂ)+I*t ∈ S := by
    refine ⟨by simpa using hτ, ?_⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    apply (norm_le_abs_re_add_abs_im _).trans
    simp [abs_of_nonneg (zero_le_one.trans hτ)]
    linarith [abs_nonneg t]
  have hb (s : ℂ) (hs : s ∈ S) : ‖deriv F s‖ ≤ Y := by
    have hn := hs.2
    rw [Metric.mem_closedBall,dist_zero_right] at hn
    exact hder s hs.1 (by linarith)
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (𝕜:=ℂ)
    (fun _ hs => hd _ hs.1) hb hconv hmem h1
  have hdist : ‖(1:ℂ)-((τ:ℂ)+I*t)‖ ≤ 2*(1/(4*Y^2)) := by
    rw [norm_sub_rev]
    apply (norm_le_abs_re_add_abs_im _).trans
    have hre := (abs_re_le_norm _).trans hnear
    have him := (abs_im_le_norm _).trans hnear
    norm_num [abs_mul] at hre him ⊢
    linarith only [hre,him,abs_nonneg t]
  have hdiff := hlip.trans (mul_le_mul_of_nonneg_left hdist hY0.le)
  rw [show Y*(2*(1/(4*Y^2))) = 1/(2*Y) by field_simp; norm_num] at hdiff
  have htri := norm_add_le (F 1-F ((τ:ℂ)+I*t)) (F ((τ:ℂ)+I*t))
  rw [sub_add_cancel] at htri
  have hs : 6/(Y^4)^8 ≤ 1/(2*Y) := by
    rw [←pow_mul,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    apply le_trans _ (pow_le_pow_right₀ hY1 (by decide : 2 ≤ 4*8))
    nlinarith only [hY,hY0]
  have hhalf : 1/Y = 2*(1/(2*Y)) := by field_simp
  linarith only [hs,hhalf,hdiff,htri,hl]

private theorem real_sample_far {Y x y z d : ℝ}
    (hY : 1296 < Y) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (htriple : 1 ≤ x^3*y^4*z)
    (hx' : x ≤ Y^4/(1/(Y^4)^9)) (hz' : z ≤ Y*(1+1/d))
    (hfar : 1/(4*Y^2) ≤ d) : 6/(Y^4)^8 ≤ y := by
  have hY0 : 0 < Y := by linarith only [hY]
  have hY1 : 1 ≤ Y := by linarith only [hY]
  have hY4 : Y ≤ Y^4 := le_self_pow₀ hY1 (by decide)
  apply sample_root hx hy hz (hY.trans_le hY4) htriple hx'
  have hinv : 1/d ≤ 4*Y^2 := by
    simpa only [one_div, inv_inv] using one_div_le_one_div_of_le (by positivity) hfar
  apply hz'.trans
  refine (mul_le_mul_of_nonneg_left (add_le_add_right hinv 1) hY0.le).trans ?_
  rw [show Y^4 = Y*(Y*Y^2) by ring]
  apply mul_le_mul_of_nonneg_left _ hY0.le
  nlinarith only [one_le_pow₀ (n:=2) hY1,mul_le_mul_of_nonneg_right hY.le (sq_nonneg Y)]

variable (K : Type) [Field K] [NumberField K] {δ : ℝ}

private theorem real_lower_sample {Y τ t : ℝ} {ξ : Ideal (𝓞 K) →*₀ ℂ}
    (hr : RealTwist ξ) (hY : 1296 < Y) (hτ : 1+1/(Y^4)^9 ≤ τ) (hτ' : τ ≤ 2)
    (hd : ∀ s : ℂ, 1 ≤ s.re → DifferentiableAt ℂ (qLFunction ξ) s)
    (hder : ∀ s : ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv (qLFunction ξ) s‖ ≤ Y)
    (hl : 1/Y ≤ ‖qLFunction ξ 1‖)
    (hz : ∀ x : ℝ, 1 < x → x ≤ 2 → ‖dedekindZeta K x‖ ≤ Y/(x-1))
    (hz' : ∀ s : ℂ, 1 < s.re → ‖s‖+2 ≤ 4*(|t|+2) →
      ‖dedekindZeta K s‖ ≤ Y * (1+1/‖s-1‖)) :
    6/(Y^4)^8 ≤ ‖qLFunction ξ ((τ:ℂ)+I*t)‖ := by
  have hY0 : 0 < Y := by linarith only [hY]
  have hτ0 : 1 < τ := (lt_add_of_pos_right _ (by positivity)).trans_le hτ
  rcases le_total ‖(τ:ℂ)+2*I*t-1‖ (1/(4*Y^2)) with hn|hn
  · exact real_sample_near hY hτ0.le hτ' hd hder hl hn
  have hs : 1 < ((τ:ℂ)+2*I*t).re := by simpa using hτ0
  have ht : ‖(τ:ℂ)+2*I*t‖+2 ≤ 4*(|t|+2) := by
    apply (add_le_add_left (norm_le_abs_re_add_abs_im _) 2).trans
    norm_num [abs_mul,abs_of_nonneg (zero_le_one.trans hτ0.le)]
    linarith [abs_nonneg t]
  have hh := qLSeries_three_four_one hr.norm_bound norm_idealOne_le_one hr.square hτ0 t
  rw [qDirCoeff_idealOne,LSeries_qRepCount_eq_dedekindZeta,LSeries_qRepCount_eq_dedekindZeta,
    ←qLFunction_eq_LSeries hr.norm_bound (by simpa using hτ0 : 1 < ((τ:ℂ)+I*t).re)] at hh
  apply real_sample_far hY (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hh _ (hz' _ hs ht) hn
  exact (hz τ hτ0 hτ').trans (div_le_div₀ (by positivity)
    (le_self_pow₀ (by linarith : 1 ≤ Y) (by decide)) (by positivity) (by linarith))

theorem real_lower_of_one (hδ : 0 < δ) (hu : δ ≤ 1/2) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1)
    {v : ℝ} (hv : 0 < v) :
    ∃ c : ℝ, 0 < c ∧ ∀ (D : ℝ) (ξ : Ideal (𝓞 K) →*₀ ℂ), 1 ≤ D → RealTwist ξ →
      DirBound ξ δ D → v / D^(ε/32) ≤ ‖qLFunction ξ 1‖ →
      ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        c / (D*(|t|+2))^ε ≤ ‖qLFunction ξ ((σ:ℂ)+I*t)‖ := by
  obtain ⟨A,hA,hzeta⟩ := zeta_right_estimate K
  obtain ⟨B,w,hB,hw,hupper⟩ := deriv_qLFunction_norm_small_power K hδ hu
    (by positivity : 0 < ε/32) (by linarith)
  obtain ⟨C,η,hC,hη,hpole⟩ := pole_strip_growth K (by positivity : 0 < ε/32) (by linarith)
  let M := 1297+A+C+1/v+B*(4:ℝ)^(ε/32)
  have hMB : B*(4:ℝ)^(ε/32) ≤ M := le_add_of_nonneg_left (by positivity)
  have hMB0 : 0 < B*(4:ℝ)^(ε/32) := by positivity
  have hMv : 0 < 1/v := by positivity
  have hMA : A ≤ M := by unfold M;linarith
  have hMC : C ≤ M := by unfold M;linarith
  have hMv' : 1/v ≤ M := by unfold M;linarith
  have hM : 1296 < M := by unfold M;linarith
  have hM0 : 0 < M := by linarith
  refine ⟨1/M^32,by positivity,fun D ξ hD hr hb hl σ t hσ hσ' => ?_⟩
  let T := D*(|t|+2)
  let P := T^(ε/32)
  have hD0 := zero_lt_one.trans_le hD
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le hD (by linarith [abs_nonneg t])
  have hT0 := zero_lt_one.trans_le hT
  have hP : 1 ≤ P := Real.one_le_rpow hT (by positivity)
  have hP0 := zero_lt_one.trans_le hP
  have hY := hM.trans_le (le_mul_of_one_le_right hM0.le hP)
  have hY4 : M*P ≤ (M*P)^4 := le_self_pow₀ (by linarith only [hY] : 1 ≤ M*P) (by decide)
  have hd (s : ℂ) (hs : 1 ≤ s.re) : DifferentiableAt ℂ (qLFunction ξ) s :=
    qLFunction_differentiableAt hδ hu hD hb (by linarith)
  have hder (s : ℂ) (hs : 1 ≤ s.re) (hl' : ‖s‖+2 ≤ 4*(|t|+2)) :
      ‖deriv (qLFunction ξ) s‖ ≤ M*P := by
    apply (hupper ξ hr.norm_bound hD hb s (by linarith)).2.trans
    have ht : D*(‖s‖+2) ≤ 4*T :=
      (mul_le_mul_of_nonneg_left hl' hD0.le).trans_eq (by unfold T; ring)
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ht (by positivity)) hB.le).trans ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hT0.le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hMB hP0.le
  have hl' : 1/(M*P) ≤ ‖qLFunction ξ 1‖ := by
    apply le_trans _ hl
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,←mul_assoc]
    exact (Real.rpow_le_rpow hD0.le (le_mul_of_one_le_right hD0.le
      (by linarith [abs_nonneg t] : 1 ≤ |t|+2)) (by positivity : 0 ≤ ε/32)).trans
        (le_mul_of_one_le_left hP0.le ((div_le_iff₀ hv).mp hMv' |>.trans_eq (mul_comm _ _)))
  have hz (x : ℝ) (hx : 1 < x) (hx' : x ≤ 2) : ‖dedekindZeta K x‖ ≤ M*P/(x-1) :=
    (hzeta _ hx hx').trans (div_le_div_of_nonneg_right
      (hMA.trans (le_mul_of_one_le_right hM0.le hP)) (sub_nonneg.mpr hx.le))
  have hz' (s : ℂ) (hs : 1 < s.re) (ht : ‖s‖+2 ≤ 4*(|t|+2)) :
      ‖dedekindZeta K s‖ ≤ M*P * (1+1/‖s-1‖) := by
    apply (((hpole s (by linarith)).2 t ht).2 hs).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul hMC (Real.rpow_le_rpow (by positivity)
      (le_mul_of_one_le_left (by positivity) hD) (by positivity)) (by positivity) hM0.le
  have lower := shifted_lower (hY.trans_le hY4) hσ hσ' hd
    (fun s hs hlb => (hder s hs hlb).trans hY4)
    (fun τ hτ hτ' => real_lower_sample K hr hY hτ hτ' hd hder hl' hz hz')
  have hp : P^32 = T^ε := by
    unfold P
    rw [← Real.rpow_mul_natCast hT0.le,show (ε/32)*((32:ℕ):ℝ)=ε by norm_num]
  rw [←pow_mul,show 4*8=32 by decide,mul_pow,hp,←div_div] at lower
  exact lower

end MaynardHeckeBoundary

namespace MaynardFiniteRay.QuadraticRay

open NumberField CMGold MaynardHeckeBoundary MaynardClassChar MaynardPrimePowerWindow Finset Filter
open scoped Classical Topology

noncomputable section

variable {K : Type} [Field K] [NumberField K] {d : Ideal (𝓞 K)} {ξ η : Ideal (𝓞 K) →*₀ ℂ}

private theorem norm_support (hd : d ≠ 0) {J : Ideal (𝓞 K)}
    (hv : vm J ≠ 0) (hbad : ¬ IsCoprime J d) :
    ∃ p ∈ d.absNorm.primeFactors, ∃ a : ℕ, p^a = J.absNorm := by
  have hJ : IsPrimePow J := by
    by_contra h
    exact hv (by rw [vm,dite_eq_right h])
  obtain ⟨P,b,hp,_,rfl⟩ := hJ
  have hproper : P ⊔ d ≠ ⊤ := fun h => hbad (Ideal.isCoprime_iff_sup_eq.mpr h).pow_left
  have h₁ : P = P ⊔ d := ((Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero).eq_of_le hproper le_sup_left
  have hdiv : P ∣ d := Ideal.dvd_iff_le.mpr (le_sup_right.trans_eq h₁.symm)
  let p := (P.under ℤ).absNorm
  have := Ideal.isPrime_of_prime hp
  let : NeZero P := ⟨hp.ne_zero⟩
  have hmem : p ∈ d.absNorm.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.absNorm_under_prime P,(Int.absNorm_under_dvd_absNorm P).trans (map_dvd Ideal.absNorm hdiv),
      (CMGold.absNorm_pos hd).ne'⟩
  refine ⟨p,hmem,P.inertiaDeg ℤ*b,?_⟩
  rw [pow_mul,map_pow,Ideal.pow_inertiaDeg p P]

private theorem log_support (hd : d ≠ 0)
    (h : ∀ J, J ≠ 0 → IsCoprime J d → ξ J = η J) (n : ℕ)
    (hne : (qLogCoeff ξ - qLogCoeff η) n ≠ 0) :
    ∃ p ∈ d.absNorm.primeFactors, ∃ a : ℕ, p^a = n := by
  by_contra hn
  apply hne
  rw [Pi.sub_apply,sub_eq_zero]
  have heq : qPrimeCoeff ξ n = qPrimeCoeff η n := by
    unfold qPrimeCoeff
    apply sum_congr rfl
    intro J hJ
    obtain ⟨hJ₀,hnJ⟩ := mem_idealLayer.mp hJ
    by_cases hz : vm J = 0
    · simp [hz]
    have hc : IsCoprime J d := by
      by_contra hbad
      apply hn
      rw [←hnJ]
      exact norm_support hd hz hbad
    rw [h J hJ₀ hc]
  rw [qLogCoeff,qLogCoeff,heq]

private theorem norm_power_term (hξ : ∀ J, ‖ξ J‖ ≤ 1) (hη : ∀ J, ‖η J‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ‖LSeries.term (qLogCoeff ξ - qLogCoeff η) s (p^a)‖ ≤ 2*(deg K:ℝ)*(1/2:ℝ)^a := by
  have hpa : 1 ≤ ((p^a:ℕ):ℝ) := by exact_mod_cast (pow_pos hp.pos a : 0 < p^a)
  have hq : ‖(qLogCoeff ξ - qLogCoeff η) (p^a)‖ ≤ 2*(deg K:ℝ) := by
    rw [Pi.sub_apply,two_mul]
    exact (norm_sub_le ..).trans (add_le_add (norm_qLogCoeff_le hξ _) (norm_qLogCoeff_le hη _))
  have hden : (2:ℝ)^a ≤ ((p^a:ℕ):ℝ)^s.re := by
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_le hpa hs.le)
    rw [Real.rpow_one]
    exact_mod_cast Nat.pow_le_pow_left hp.two_le a
  rw [LSeries.term_of_ne_zero (pow_ne_zero a hp.ne_zero),norm_div,
    Complex.norm_natCast_cpow_of_pos (pow_pos hp.pos _),div_pow,one_pow,←mul_div_assoc,mul_one]
  exact div_le_div₀ (by positivity) hq (by positivity) hden

private theorem log_difference_bound (hξ : ∀ J, ‖ξ J‖ ≤ 1) (hη : ∀ J, ‖η J‖ ≤ 1)
    (hd : d ≠ 0) (h : ∀ J, J ≠ 0 → IsCoprime J d → ξ J = η J)
    {s : ℂ} (hs : 1 < s.re) :
    ‖LSeries (qLogCoeff ξ) s - LSeries (qLogCoeff η) s‖ ≤
      (d.absNorm.primeFactors.card:ℝ) * (4*(deg K:ℝ)) := by
  let F := LSeries.term (qLogCoeff ξ - qLogCoeff η) s
  have hx := LSeriesSummable_qLogCoeff hξ hs
  have hy := LSeriesSummable_qLogCoeff hη hs
  have hf : Summable F := hx.sub hy
  rw [←LSeries_sub hx hy]
  apply (norm_tsum_le_tsum_norm hf.norm).trans
  apply Real.tsum_le_of_sum_le (fun _ => norm_nonneg _)
  intro T
  let E := range (T.sup id + 1)
  let S := d.absNorm.primeFactors ×ˢ E
  let power := fun w : ℕ × ℕ => w.1^w.2
  have hsub : (T.filter fun n => ‖F n‖ ≠ 0) ⊆ S.image power := by
    intro n hn
    obtain ⟨ht,hne⟩ := mem_filter.mp hn
    have hq : (qLogCoeff ξ - qLogCoeff η) n ≠ 0 := by
      intro hz
      apply hne
      by_cases hn : n = 0
      · rw [hn,show F 0 = 0 from LSeries.term_zero ..,norm_zero]
      rw [show F n = _ from LSeries.term_of_ne_zero hn _ _,hz,zero_div,norm_zero]
    obtain ⟨p,hp,a,ha⟩ := log_support hd h n hq
    have hale : a < n := ha ▸ Nat.lt_pow_self (Nat.prime_of_mem_primeFactors hp).one_lt
    have hnmax : n ≤ T.sup id := Finset.le_sup (f:=id) ht
    exact mem_image.mpr ⟨(p,a),mem_product.mpr ⟨hp,mem_range.mpr (by omega)⟩,ha⟩
  have hg : ∑ a ∈ E, (1/2:ℝ)^a ≤ 2 := by
    have h0 : (0:ℝ) ≤ 1/2 := by norm_num
    have h1 : (1/2:ℝ) < 1 := by norm_num
    apply ((summable_geometric_of_lt_one h0 h1).sum_le_tsum E (fun _ _ => by positivity)).trans
    rw [tsum_geometric_of_lt_one h0 h1]
    norm_num
  calc
    _ = ∑ n ∈ T with ‖F n‖ ≠ 0, ‖F n‖ := (sum_filter_ne_zero (f:=fun i => ‖F i‖) T).symm
    _ ≤ ∑ n ∈ S.image power, ‖F n‖ :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
    _ ≤ ∑ w ∈ S, ‖F (power w)‖ := sum_image_le_of_nonneg (fun _ _ => norm_nonneg _)
    _ = ∑ p ∈ d.absNorm.primeFactors, ∑ a ∈ E, ‖F (p^a)‖ := sum_product ..
    _ ≤ ∑ _p ∈ d.absNorm.primeFactors, 4*(deg K:ℝ) := by
      apply sum_le_sum
      intro p hp
      apply (sum_le_sum (fun a _ => norm_power_term hξ hη hs (Nat.prime_of_mem_primeFactors hp) a)).trans
      rw [←mul_sum]
      exact (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 2*(deg K:ℝ))).trans_eq (by ring)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

private theorem comparison_right (hξ : ∀ J, ‖ξ J‖ ≤ 1) (hη : ∀ J, ‖η J‖ ≤ 1)
    (hd : d ≠ 0) (h : ∀ J, J ≠ 0 → IsCoprime J d → ξ J = η J)
    {s : ℂ} (hs : 1 < s.re) :
    ‖qLFunction ξ s‖ ≤ Real.exp ((d.absNorm.primeFactors.card:ℝ)*(4*(deg K:ℝ))) *
      ‖qLFunction η s‖ := by
  have hlog := (Complex.re_le_norm _).trans (log_difference_bound hξ hη hd h hs)
  rw [Complex.sub_re] at hlog
  rw [qLFunction_eq_LSeries hξ hs,qLFunction_eq_LSeries hη hs,
    LSeries_qDirCoeff_eq_exp_qLogCoeff hξ hs,LSeries_qDirCoeff_eq_exp_qLogCoeff hη hs,
    Complex.norm_exp,Complex.norm_exp,←Real.exp_add,Real.exp_le_exp]
  exact sub_le_iff_le_add.mp hlog

theorem comparison_one (hξ : ∀ J, ‖ξ J‖ ≤ 1) (hη : ∀ J, ‖η J‖ ≤ 1)
    (hcξ : ContinuousAt (qLFunction ξ) 1) (hcη : ContinuousAt (qLFunction η) 1)
    (hd : d ≠ 0) (h : ∀ J, J ≠ 0 → IsCoprime J d → ξ J = η J) :
    ‖qLFunction ξ 1‖ ≤ Real.exp ((d.absNorm.primeFactors.card:ℝ)*(4*(deg K:ℝ))) *
      ‖qLFunction η 1‖ := by
  have hcast : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] 1) (𝓝 1) := by
    simpa only [Complex.ofReal_one] using
      (Complex.continuous_ofReal.continuousWithinAt (s:=Set.Ioi 1) (x:=1)).tendsto
  refine le_of_tendsto_of_tendsto (hcξ.norm.tendsto.comp hcast)
    ((hcη.norm.tendsto.comp hcast).const_mul _) ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact comparison_right hξ hη hd h (s:=(x:ℂ)) hx

private theorem continuous_one {χ : MulChar (𝓞 K ⧸ d) ℂ} (h : Realizes χ ξ)
    (hd : d ≠ 0) (hχ : χ ≠ 1) : ContinuousAt (qLFunction ξ) 1 := by
  obtain ⟨A,M,hA,hb⟩ := ray_dir_bound_uniform K
  obtain ⟨hδ,hu⟩ := saving_bounds K
  have hd1 : 1 ≤ (d.absNorm:ℝ) := by exact_mod_cast CMGold.absNorm_pos hd
  have hD := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hd1 (n:=M))
  exact (qLFunction_differentiableAt hδ hu hD (hb d hd χ hχ ξ h)
    (s:=1) (by simp [hδ])).continuousAt

theorem related_lower (r : QuadraticRay K) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : QuadraticRay K, ¬ independent r s →
      c * s.size^(-ε) ≤ ‖qLFunction s.ξ 1‖ := by
  let : Finite (Character K) := Finite.of_equiv _ (dual K).toEquiv
  let W := fun ψ : Character K => ‖qLFunction (idealTwist ψ * r.ξ) 1‖
  obtain ⟨ψ₀,hψ₀⟩ := Finite.exists_min W
  have hW : 0 < W ψ₀ := norm_pos_iff.mpr (finite_ray_qL_nonzero
    (r.eval.twist ψ₀) r.hd r.nonprincipal (by simp))
  let L := 4*(deg K:ℝ)
  obtain ⟨A,hA,hsub⟩ := omega_subpower ⌈Real.exp L⌉₊ ε hε
  have hr := r.size_pos
  refine ⟨W ψ₀ / (A*r.size^ε),by positivity,?_⟩
  intro s hs
  have ht := s.size_pos
  obtain ⟨ψ,hψ⟩ := related_twist r s hs
  have htwist := r.eval.twist ψ
  have hmod := mul_ne_zero r.hd s.hd
  have hcomp := comparison_one (htwist.norm_le r.hd) s.realTwist.norm_bound
    (continuous_one htwist r.hd r.nonprincipal) (continuous_one s.eval s.hd s.nonprincipal) hmod
    (fun J hn hc => (hψ J hn hc).symm)
  let N := (r.d*s.d).absNorm
  have hN : 0 < N := CMGold.absNorm_pos hmod
  have hN' : (N:ℝ) = r.size*s.size := by unfold N size; rw [map_mul,Nat.cast_mul]
  have hbound : Real.exp ((N.primeFactors.card:ℝ)*L) ≤ A*(r.size^ε*s.size^ε) := by
    rw [Real.exp_nat_mul,← Real.mul_rpow hr.le ht.le,←hN']
    exact (pow_le_pow_left₀ (Real.exp_pos L).le (Nat.le_ceil _) _).trans (hsub N hN)
  rw [Real.rpow_neg ht.le,←div_eq_mul_inv,div_div]
  apply (div_le_iff₀ (by positivity)).mpr
  refine (hψ₀ ψ).trans (hcomp.trans ?_)
  rw [mul_comm ‖qLFunction s.ξ 1‖,mul_assoc A]
  exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _)

end
end MaynardFiniteRay.QuadraticRay

namespace MaynardFiniteRay

open NumberField Complex CMGold MaynardClassChar MaynardHeckeBoundary Filter
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem enlarge_dir_bound {ξ : Ideal (𝓞 K) →*₀ ℂ} {δ C D : ℝ}
    (hb : DirBound ξ δ C) (hc : C ≤ D) : DirBound ξ δ D := by
  intro N hN
  exact (hb N hN).trans (mul_le_mul_of_nonneg_right hc (by positivity))

private theorem ray_uniform_square (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, ∃ M : ℕ, 1 ≤ C ∧ ∀ d : Ideal (𝓞 K), d ≠ 0 →
      ∀ χ : MulChar (𝓞 K ⧸ d) ℂ, χ ≠ 1 → ∀ ξ, Realizes χ ξ →
      let D := C*(d.absNorm:ℝ)^(M+1)
      (d.absNorm:ℝ) ≤ D ∧ DirBound ξ (saving K) D ∧
        (RealTwist ξ ∨ ∃ η, PairBound ξ η (saving K) D) := by
  obtain ⟨A,M,hA,h⟩ := ray_dir_bound_uniform K
  obtain ⟨B,hB,hb⟩ := class_dir_bound K
  have hC : 1 ≤ max A B := hA.trans (le_max_left _ _)
  refine ⟨max A B,M,hC,fun d hd χ hχ ξ hξ => ?_⟩
  let D := max A B * (d.absNorm:ℝ)^(M+1)
  have hn : 1 ≤ (d.absNorm:ℝ) := by exact_mod_cast CMGold.absNorm_pos hd
  have hD : (d.absNorm:ℝ) ≤ D :=
    (le_self_pow₀ hn (Nat.succ_ne_zero _)).trans (le_mul_of_one_le_left (by positivity) hC)
  have hAD : A * (d.absNorm:ℝ)^M ≤ D :=
    mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ hn (Nat.le_succ _)) (by positivity)
      (zero_le_one.trans hC)
  have hBD : B ≤ D := (le_max_right A B).trans (le_mul_of_one_le_right (zero_le_one.trans hC)
    (one_le_pow₀ hn))
  have hdir := enlarge_dir_bound (h d hd χ hχ ξ hξ) hAD
  refine ⟨hD,hdir,?_⟩
  by_cases hχ' : χ^2 = 1
  · obtain ⟨ψ,hψ⟩ := square_descent hd hξ hχ'
    by_cases hp : ψ = 1
    · left
      intro J hJ
      have hj : J ≠ 0 := fun heq => hJ (heq ▸ map_zero ξ)
      rw [← hψ J hJ,hp,idealTwist_apply _ hj,MonoidHom.one_apply]
    exact Or.inr ⟨idealTwist ψ,hn.trans hD,hξ.norm_le hd,norm_idealTwist _,hψ,hdir,
      enlarge_dir_bound (hb ψ hp) hBD⟩
  have hsq := hξ.mul hξ
  rw [← sq χ] at hsq
  exact Or.inr ⟨ξ*ξ,hn.trans hD,hξ.norm_le hd,hsq.norm_le hd,fun J _ => (sq (ξ J)).symm,hdir,
    enlarge_dir_bound (h _ hd _ hχ' _ hsq) hAD⟩

def finiteRayFamily (K : Type) [Field K] [NumberField K] (C : ℝ) (M : ℕ)
    (D : ℝ) (ξ : Ideal (𝓞 K) →*₀ ℂ) : Prop :=
  ∃ d : Ideal (𝓞 K), d ≠ 0 ∧ ∃ χ : MulChar (𝓞 K ⧸ d) ℂ, χ ≠ 1 ∧ Realizes χ ξ ∧
    D = C * (d.absNorm:ℝ)^(M+1)

theorem ray_uniform_strip_of_siegel (K : Type) [Field K] [NumberField K]
    (hsiegel : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ c : ℝ, 0 < c ∧
      ∀ r : QuadraticRay K, c * r.size ^ (-ε) ≤ ‖qLFunction r.ξ 1‖) :
    ∃ C : ℝ, ∃ M : ℕ, 1 ≤ C ∧ UniformStrip (saving K) (finiteRayFamily K C M) := by
  obtain ⟨C,M,hC,hs⟩ := ray_uniform_square K
  obtain ⟨hδ,hu⟩ := saving_bounds K
  refine ⟨C,M,hC,?_,?_⟩
  · rintro _ ξ ⟨d,hd,χ,hχ,hξ,rfl⟩
    obtain ⟨hD,hb,_⟩ := hs d hd χ hχ ξ hξ
    have hn : 1 ≤ (d.absNorm:ℝ) := by exact_mod_cast CMGold.absNorm_pos hd
    exact ⟨hn.trans hD,hξ.norm_le hd,hb⟩
  intro ε hε hε'
  obtain ⟨v,hv,hv'⟩ := hsiegel (ε/32) (by positivity) (by linarith)
  obtain ⟨c,hc,hr⟩ := real_lower_of_one K hδ hu ε hε hε' hv
  obtain ⟨c',hc',hnr⟩ := nonquadratic_lower K hδ hu ε hε hε'
  refine ⟨min c c',lt_min hc hc',?_⟩
  rintro _ ξ ⟨d,hd,χ,hχ,hξ,rfl⟩ σ t hσ huσ
  let D := C * (d.absNorm:ℝ)^(M+1)
  obtain ⟨hD,hb,hcases⟩ := hs d hd χ hχ ξ hξ
  have hn : 1 ≤ (d.absNorm:ℝ) := by exact_mod_cast CMGold.absNorm_pos hd
  have hD0 : 0 < D := zero_lt_one.trans_le (hn.trans hD)
  rcases hcases with hreal|⟨η,hη⟩
  · let r : QuadraticRay K := ⟨d,hd,χ,hχ,ξ,hξ,hreal⟩
    have hr0 := r.size_pos
    have hlo : v / D^(ε/32) ≤ ‖qLFunction ξ 1‖ := by
      apply le_trans _ (hv' r)
      rw [Real.rpow_neg hr0.le,←div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hv.le (by positivity)
        (Real.rpow_le_rpow hr0.le hD (by positivity))
    exact (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      (hr D ξ (hn.trans hD) hreal hb hlo σ t hσ huσ)
  exact (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans
    (hnr D ξ η hη σ t hσ huσ)

theorem ray_log_saving_of_strip (K : Type) [Field K] [NumberField K]
    (hs : ∃ C : ℝ, ∃ M : ℕ, 1 ≤ C ∧ UniformStrip (saving K) (finiteRayFamily K C M))
    (ε : ℝ) (hε : 0 < ε) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ d : Ideal (𝓞 K), d ≠ 0 →
      ∀ χ : MulChar (𝓞 K ⧸ d) ℂ, χ ≠ 1 → ∀ ξ, Realizes χ ξ →
      ‖∑ J ∈ idealBall K ⌊x⌋₊, (vm J:ℂ)*ξ J‖ ≤
        C * (d.absNorm:ℝ)^ε * x / (Real.log x)^A := by
  obtain ⟨B,M,hB,h⟩ := hs
  obtain ⟨hδ,hu⟩ := saving_bounds K
  let E := ε / ((M+1:ℕ):ℝ)
  have hE : 0 < E := by unfold E; positivity
  have hB0 := zero_lt_one.trans_le hB
  obtain ⟨C,hC,hc⟩ := saving_of_uniform_strip K hδ hu h E hE A hA
  refine ⟨C*B^E,by positivity,?_⟩
  filter_upwards [hc] with x hx
  intro d hd χ hχ ξ hξ
  have hsx := hx _ ξ ⟨d,hd,χ,hχ,hξ,rfl⟩
  rw [Real.mul_rpow hB0.le (by positivity),← Real.rpow_natCast_mul (by positivity),
    show ((M+1 : ℕ):ℝ)*E = ε by unfold E; field_simp,← mul_assoc] at hsx
  exact hsx

end
end MaynardFiniteRay

namespace MaynardFiniteRay

open NumberField CMGold MaynardClassChar MaynardHeckeBoundary Filter
open scoped Classical

theorem QuadraticRay.siegel (K : Type) [Field K] [NumberField K] (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : QuadraticRay K, c * r.size ^ (-ε) ≤ ‖qLFunction r.ξ 1‖ := by
  have h := lt_min hε zero_lt_one
  obtain ⟨c,hc,hlo⟩ := QuadraticRay.siegel_of_related K _ h (min_le_right ..)
    (fun r => r.related_lower _ h)
  exact ⟨c,hc,fun r => (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le r.size_ge_one (neg_le_neg (min_le_left ..))) hc.le).trans
      (hlo r)⟩

theorem ray_uniform_strip (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, ∃ M : ℕ, 1 ≤ C ∧ UniformStrip (saving K) (finiteRayFamily K C M) :=
  ray_uniform_strip_of_siegel K (fun ε hε _ => QuadraticRay.siegel K ε hε)

theorem ray_log_saving (K : Type) [Field K] [NumberField K]
    (ε : ℝ) (hε : 0 < ε) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ d : Ideal (𝓞 K), d ≠ 0 →
      ∀ χ : MulChar (𝓞 K ⧸ d) ℂ, χ ≠ 1 → ∀ ξ, Realizes χ ξ →
      ‖∑ J ∈ idealBall K ⌊x⌋₊, (vm J:ℂ)*ξ J‖ ≤
        C * (d.absNorm:ℝ)^ε * x / (Real.log x)^A :=
  ray_log_saving_of_strip K (ray_uniform_strip K) ε hε A hA

theorem ray_log_uniform (K : Type) [Field K] [NumberField K]
    (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ d : Ideal (𝓞 K), d ≠ 0 →
      (d.absNorm:ℝ) ≤ (Real.log x)^B → ∀ χ : MulChar (𝓞 K ⧸ d) ℂ, χ ≠ 1 →
      ∀ ξ, Realizes χ ξ →
      ‖∑ J ∈ idealBall K ⌊x⌋₊, (vm J:ℂ)*ξ J‖ ≤ C * x / (Real.log x)^A := by
  obtain ⟨C,hC,h⟩ := ray_log_saving K 1 zero_lt_one (B+A) (by positivity)
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with x hx hx1
  intro d hd hnorm χ hχ ξ hξ
  have hx0 := zero_lt_one.trans hx1
  have hl := Real.log_pos hx1
  have hbound := hx d hd χ hχ ξ hξ
  rw [Real.rpow_one, Real.rpow_add hl] at hbound
  refine hbound.trans ?_
  calc
    _ ≤ C * (Real.log x)^B * x / ((Real.log x)^B * (Real.log x)^A) := by gcongr
    _ = _ := by field_simp

end MaynardFiniteRay

namespace MaynardFiniteRay

open NumberField CMGold MaynardClassOrbit MaynardClassChar Finset Filter
open scoped Classical nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K] {d : Ideal (𝓞 K)}

theorem average_projection_bound {ι : Type*} [Fintype ι] [One ι]
    {E : ℝ} {f g : ℂ} {w F : ι → ℂ}
    (hw : ∀ i, ‖w i‖ = 1) (h1 : w 1 = 1)
    (hf : (∑ i, w i * F i) = (Fintype.card ι : ℂ)*f)
    (hp : ‖F 1 - g‖ ≤ E) (h : ∀ i, i ≠ 1 → ‖F i‖ ≤ E) :
    ‖f - g/(Fintype.card ι : ℂ)‖ ≤ E := by
  have hm : (Fintype.card ι:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hsum : ‖∑ i : ι, (w i * F i - if i=1 then g else 0)‖ ≤ ∑ _i : ι, E := by
    apply norm_sum_le_of_le
    intro i _
    by_cases hi : i=1
    · subst i
      simpa only [h1,one_mul,↓reduceIte] using hp
    rw [ite_eq_right hi,sub_zero,norm_mul,hw,one_mul]
    exact h i hi
  rw [sum_sub_distrib,hf,Fintype.sum_ite_eq' (1:ι) (fun _ => g),sum_const,
    card_univ,nsmul_eq_mul] at hsum
  apply (mul_le_mul_iff_right₀ (show 0 < (Fintype.card ι:ℝ) by positivity)).mp
  rw [←Complex.norm_natCast,←norm_mul,mul_sub,mul_div_cancel₀ _ hm,Complex.norm_natCast]
  exact hsum

theorem uniform_class_projection {ξ : Ideal (𝓞 K) →*₀ ℂ} (C : ClassGroup (𝓞 K)) {X : ℕ} {E : ℝ}
    (h : ∀ ψ : Character K, ‖∑ J ∈ idealBall K X, (vm J:ℂ)*(idealTwist ψ*ξ) J‖ ≤ E) :
    ‖∑ J ∈ idealBall K X with idealClass J = C, (vm J:ℂ)*ξ J‖ ≤ E := by
  let F (D : ClassGroup (𝓞 K)) := ∑ J ∈ idealBall K X, (vm J:ℂ) * (idealTwist (dual K D) * ξ) J
  have he : dual K 1 C⁻¹ = 1 := by rw [map_one,MonoidHom.one_apply]
  have ht := average_projection_bound (F:=F) (w:=fun D => dual K D C⁻¹) (E:=E)
    (g:=0) (fun D => norm_class_char _ _) he (class_fourier_vm ξ C X)
    (by simpa only [F,sub_zero] using h (dual K 1)) (fun D _ => h (dual K D))
  simpa only [zero_div,sub_zero] using ht

theorem principal_uniform (K : Type) [Field K] [NumberField K]
    (ε : ℝ) (hε : 0 < ε) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ d : Ideal (𝓞 K), d ≠ 0 →
      ∀ ξ, Realizes (1 : MulChar (𝓞 K ⧸ d) ℂ) ξ →
      ∀ J : (Ideal (𝓞 K))⁰, IsCoprime J.val d →
      let S := (idealBall K ⌊x⌋₊).filter (fun I => idealClass I=(ClassGroup.mk0 J)⁻¹)
      ‖ξ J.val * (∑ I ∈ S, (vm I:ℂ)*ξ I) - (x:ℂ)/(classNumber K:ℂ)‖ ≤
        C*(d.absNorm:ℝ)^ε*x/(Real.log x)^A := by
  obtain ⟨B,hB,h⟩ := class_vm_uniform K A hA
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let D := 1/(Real.log 2 * ε)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D+B,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (2:ℝ),OAI.LargePrimeGaps.eventually_log_rpow_le_rpow
    (A+1) zero_lt_one] with x hmain hx hlog
  intro d hd ξ hξ J hc S
  have hn : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hx0 : 0 < x := by linarith
  have hlx := Real.log_pos (show 1 < x by linarith)
  have hn0 : 0 < (⌊x⌋₊:ℝ) := by exact_mod_cast (show 0 < ⌊x⌋₊ by omega)
  have hm := Real.log_le_log hn0 (Nat.floor_le hx0.le)
  have hq : 1 ≤ (d.absNorm:ℝ) := by exact_mod_cast CMGold.absNorm_pos hd
  have hq0 := zero_le_one.trans hq
  rw [Real.rpow_one,Real.rpow_add_one hlx.ne'] at hlog
  have he : ‖ξ J.val * (∑ I ∈ S, (vm I:ℂ)*ξ I) - ∑ I ∈ S, (vm I:ℂ)‖ ≤
      D*(d.absNorm:ℝ)^ε*x/(Real.log x)^A := by
    rw [norm_sub_rev]
    apply (principal_ray_vm_error hd hξ J hc _ hn).trans
    calc
      _ ≤ Real.log x / Real.log 2 * ((d.absNorm:ℝ)^ε / ε) :=
        mul_le_mul (div_le_div_of_nonneg_right hm h2.le) (Real.log_le_rpow_div hq0 hε)
          (Real.log_nonneg hq) (by positivity)
      _ = D * (d.absNorm:ℝ)^ε * Real.log x := by unfold D; ring
      _ ≤ _ := by
        rw [le_div_iff₀ (by positivity),mul_assoc _ (Real.log x),mul_comm (Real.log x)]
        exact mul_le_mul_of_nonneg_left hlog (by positivity)
  have hm' : ‖(∑ I ∈ S, (vm I:ℂ)) - (x:ℂ)/(classNumber K:ℂ)‖ ≤
      B*(d.absNorm:ℝ)^ε*x/(Real.log x)^A := by
    have hc' := hmain (ClassGroup.mk0 J)⁻¹
    rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_sum,
      Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast, inv_mul_eq_div] at hc'
    apply hc'.trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hB.le (Real.one_le_rpow hq hε.le)) hx0.le) (by positivity)
  rw [add_mul,add_mul,add_div]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∑ I ∈ S, (vm I:ℂ)) _).trans (add_le_add he hm')

theorem generator_vm_saving (K : Type) [Field K] [NumberField K]
    (ε : ℝ) (hε : 0 < ε) (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop, ∀ d : Ideal (𝓞 K), d ≠ 0 →
      ∀ J : (Ideal (𝓞 K))⁰, IsCoprime J.val d → ∀ a : (𝓞 K ⧸ d)ˣ,
      |(∑ I ∈ idealBall K ⌊x⌋₊ with generatorResidue J a I, vm I) - residueDensity d*x| ≤
        B*(d.absNorm:ℝ)^ε*x/(Real.log x)^A := by
  obtain ⟨B,hB,h⟩ := ray_log_saving K ε hε A hA
  obtain ⟨C,hC,hp⟩ := principal_uniform K ε hε A hA
  refine ⟨max B C,hB.trans_le (le_max_left ..),?_⟩
  filter_upwards [h,hp,eventually_gt_atTop (1:ℝ)] with x hx h1 hx1
  intro d hd J hc a
  have hx0 := zero_lt_one.trans hx1
  have hl := Real.log_pos hx1
  let : Finite (𝓞 K ⧸ d) := Ring.HasFiniteQuotients.finiteQuotient hd
  let : Fintype (𝓞 K ⧸ d) := Fintype.ofFinite _
  choose η hη using fun T => exists_realizing (residueCharacter d T) (residueCharacter_unit d T)
  let F (T : Residues d) := η T J.val * ∑ I ∈ idealBall K ⌊x⌋₊ with
    idealClass I = (ClassGroup.mk0 J)⁻¹, (vm I:ℂ)*η T I
  let w (T : Residues d) := residueCharacter d T (↑(a⁻¹))
  let E := fun D : ℝ => D * (d.absNorm:ℝ)^ε * x/(Real.log x)^A
  have hmon : Monotone E := by
    intro D D' hD
    dsimp only [E]
    gcongr
  have hw : w 1 = 1 := by unfold w; rw [residueCharacter_one,MulChar.one_apply_coe]
  have hwu (T : Residues d) : ‖w T‖ = 1 := by
    unfold w
    rw [residueCharacter_apply]
    exact ((residueDual d T).isOfFinOrder
      (isOfFinOrder_of_finite (QuotientGroup.mk' (unitImage d) a⁻¹))).norm_eq_one
  have hp' : Realizes (1 : MulChar (𝓞 K ⧸ d) ℂ) (η 1) := by
    simpa only [residueCharacter_one] using hη 1
  have hprincipal : ‖F 1 - (x:ℂ)/(classNumber K:ℂ)‖ ≤ E (max B C) :=
    (h1 d hd _ hp' J hc).trans (hmon (le_max_right ..))
  have hne (T : Residues d) (hT : T≠1) : ‖F T‖ ≤ E (max B C) := by
    unfold F
    rw [norm_mul,(hη T).norm_of_coprime hd J hc, one_mul]
    apply le_trans _ (hmon (le_max_left ..))
    exact uniform_class_projection _ (fun ψ =>
      hx d hd _ (residueCharacter_ne_one d hT) _ ((hη T).twist ψ))
  have hu := average_projection_bound hwu hw (residue_fourier_vm η hη J a ⌊x⌋₊) hprincipal hne
  rw [residueDensity,Nat.card_eq_fintype_card,← Real.norm_eq_abs,← Complex.norm_real,
    Complex.ofReal_sub,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_mul,
    Complex.ofReal_natCast,Complex.ofReal_natCast, inv_mul_eq_div, ← div_div]
  exact hu

theorem generator_vm_polylog (K : Type) [Field K] [NumberField K]
    (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ d : Ideal (𝓞 K), d ≠ 0 →
      (d.absNorm:ℝ) ≤ (Real.log x)^B →
      ∀ J : (Ideal (𝓞 K))⁰, IsCoprime J.val d → ∀ a : (𝓞 K ⧸ d)ˣ,
      |(∑ I ∈ idealBall K ⌊x⌋₊ with generatorResidue J a I, vm I) - residueDensity d*x| ≤
        C*x/(Real.log x)^A := by
  obtain ⟨C,hC,h⟩ := generator_vm_saving K 1 zero_lt_one (B+A) (by positivity)
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with x hx hx1
  intro d hd hn J hc a
  have hx0 := zero_lt_one.trans hx1
  have hl := Real.log_pos hx1
  have hbound := hx d hd J hc a
  rw [Real.rpow_one,Real.rpow_add hl] at hbound
  refine hbound.trans ?_
  calc
    _ ≤ C * (Real.log x)^B * x / ((Real.log x)^B * (Real.log x)^A) := by gcongr
    _ = _ := by field_simp

theorem residueCard_le_norm (hd : d ≠ 0) : Nat.card (Residues d) ≤ d.absNorm := by
  let : Finite (𝓞 K ⧸ d) := Ring.HasFiniteQuotients.finiteQuotient hd
  rw [Ideal.absNorm_eq_natCard]
  exact (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective (unitImage d))).trans
    (Nat.card_le_card_of_injective (Units.val : (𝓞 K ⧸ d)ˣ → (𝓞 K ⧸ d)) Units.val_injective)

theorem density_lower (hd : d ≠ 0) :
    1 ≤ residueDensity d * (classNumber K:ℝ) * (d.absNorm:ℝ) := by
  have h := (residueDensity_bounds hd).1
  have hc : 0 < (classNumber K:ℝ) := by exact_mod_cast classNumber_pos K
  have hu : 0 < (Nat.card (Residues d) : ℝ) := by
    let : Finite (𝓞 K ⧸ d) := Ring.HasFiniteQuotients.finiteQuotient hd
    exact_mod_cast Nat.card_pos
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (show (Nat.card (Residues d):ℝ) ≤ d.absNorm by exact_mod_cast residueCard_le_norm hd)
    (mul_pos h hc).le)
  rw [residueDensity,mul_assoc,inv_mul_cancel₀ (by positivity)]

end
end MaynardFiniteRay
