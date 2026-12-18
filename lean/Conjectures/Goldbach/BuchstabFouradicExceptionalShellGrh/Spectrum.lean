import Conjectures.Goldbach.BuchstabFouradicExceptionalShellGrh.Arithmetic

namespace PrimePairSieve.Shell
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

/- Based on GrhGoldbachExceptionDensity by subfish-zhou, revision
   944da691d2d02f918c8112399310a7a406da20d1, Apache-2.0. -/
open Complex MeasureTheory Set Filter
open scoped Topology Interval

private noncomputable def archKernel (a y b : ℝ) : ℂ :=
  Complex.exp ((↑(-2*Real.pi*b*y):ℂ)*I) / ((a:ℂ)-2*Real.pi*b*I)^2

private theorem norm_archKernel (a y b : ℝ) :
    ‖archKernel a y b‖ = 1/(a^2+(2*Real.pi*b)^2) := by
  rw [archKernel,norm_div,Complex.norm_exp,norm_pow,Complex.sq_norm,Complex.normSq_apply]
  simp
  ring

private theorem archKernel_integrable {a : ℝ} (ha : 0<a) (y : ℝ) :
    Integrable (archKernel a y) := by
  let m := min (a^2) 1
  have hm : 0 < m := lt_min (sq_pos_of_pos ha) zero_lt_one
  have hc : (2*Real.pi)^2 ≥ (1:ℝ) :=
    one_le_pow₀ (by linarith [Real.pi_gt_three])
  apply ((integrable_inv_one_add_sq).const_mul m⁻¹).mono'
  · exact (by unfold archKernel; fun_prop : Measurable (archKernel a y)).aestronglyMeasurable
  · filter_upwards with b
    rw [norm_archKernel,one_div,← mul_inv_rev]
    apply inv_anti₀ (by positivity)
    have h₁ := min_le_left (a^2) 1
    have h₂ := (min_le_right (a^2) 1).trans hc
    dsimp [m] at *
    nlinarith only [h₁,mul_le_mul_of_nonneg_right h₂ (sq_nonneg b)]

theorem arch_tail {a y h : ℝ} (ha : 0<a) (hy : 0<y) (hh : 0<h) :
    ‖(∫ b : ℝ in -h..h, Complex.exp ((↑(-2*Real.pi*b*y):ℂ)*I) /
      ((a:ℂ)-2*Real.pi*b*I)^2) - y*Complex.exp ((-a:ℂ)*y)‖ ≤ (2/((2*Real.pi)^2))/h := by
  let f := archKernel a y
  have hf : Integrable f := archKernel_integrable ha y
  have hfull : ∫ b, f b = y*Complex.exp ((-a:ℂ)*y) := archimedean_integral ha hy
  change ‖(∫ b in -h..h, f b) - _‖ ≤ _
  rw [intervalIntegral.integral_of_le (by linarith : -h≤h),← hfull,
    ← integral_add_compl measurableSet_Ioc hf,sub_add_cancel_left,norm_neg,
    compl_Ioc,setIntegral_union (Set.disjoint_left.mpr (fun x hx hx' => by
      have hx₁ : x ≤ -h := hx
      have hx₂ : h < x := hx'
      linarith)) measurableSet_Ioi hf.integrableOn hf.integrableOn]
  let c := ((2*Real.pi)^2)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hmajor (t : ℝ) (ht : 0 < |t|) : ‖f t‖ ≤ c*(1/t^2) := by
    rw [show ‖f t‖ = 1/(a^2+(2*Real.pi*t)^2) from norm_archKernel a y t]
    have htp := abs_pos.mp ht
    rw [mul_pow]
    apply (one_div_le_one_div_of_le (by positivity : 0 < (2*Real.pi)^2*t^2)
      (le_add_of_nonneg_left (sq_nonneg a))).trans_eq
    unfold c
    ring
  have hI := integrableOn_Ioi_rpow_of_lt (show (-2:ℝ) < -1 by norm_num) hh
  have hmass : (∫ t in Ioi h, t^(-2:ℝ)) = 1/h := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hh]
    norm_num [Real.rpow_neg hh.le,one_div]
  have hcomp {g : ℝ → ℂ} (hg : Integrable g)
      (hdom : ∀ t ∈ Ioi h, ‖g t‖ ≤ c*(1/t^2)) : ‖∫ t in Ioi h, g t‖ ≤ c*(1/h) := by
    apply (norm_integral_le_integral_norm _).trans
    rw [← hmass,← integral_const_mul]
    apply setIntegral_mono_on hg.norm.integrableOn (hI.const_mul c) measurableSet_Ioi
    intro t ht
    have hpos : 0<t := hh.trans ht
    simpa only [Real.rpow_neg hpos.le,Real.rpow_two,one_div] using hdom t ht
  have hleft : ‖∫ t in Iic (-h), f t‖ ≤ c*(1/h) := by
    rw [← integral_comp_neg_Ioi]
    apply hcomp hf.comp_neg
    intro t ht
    have hpos : 0<t := hh.trans ht
    simpa [neg_sq] using hmajor (-t) (by simp [abs_of_pos hpos,hpos])
  have hright := hcomp hf (fun t ht => hmajor t (by rw [abs_of_pos (hh.trans ht)]; exact hh.trans ht))
  apply (norm_add_le ..).trans
  exact (add_le_add hleft hright).trans_eq (by unfold c; ring)

end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

/- Based on GrhGoldbachExceptionDensity by subfish-zhou, revision
   944da691d2d02f918c8112399310a7a406da20d1, Apache-2.0. -/
open ArithmeticFunction Complex AddCircle MeasureTheory GoldbachDensityCircle
open scoped Topology Interval
private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

open Set in
private theorem arcTerm_square_coeff (X P : ℝ) (W : ℕ → ℝ → ℂ) (i : ℕ × ℕ)
    (hh : 0 ≤ arcWidth X P i.1) (hsmall : arcWidth X P i.1 < 1/2) (k : ℤ) :
    fourierCoeff (fun x => (arcTerm X P W i x)^2) k =
      fourier (-k) (arcCenter i : AddCircle (1:ℝ)) *
        ∫ t : ℝ in -(arcWidth X P i.1)..arcWidth X P i.1,
          fourier (-k) (t : AddCircle (1:ℝ)) * W i.1 t ^ 2 := by
  let w := arcWidth X P i.1
  let C := fun t : ℝ => (Icc (-w) w).indicator (fun b => W i.1 b ^ 2) t
  let g := AddCircle.liftIoc 1 (-1/2:ℝ) C
  have he : (fun x => (arcTerm X P W i x)^2) =
      fun x => g (x-(arcCenter i : AddCircle (1:ℝ))) := by
    funext x
    let t := arcCoordinate i x
    change (if |t| ≤ w then W i.1 t else 0)^2 = C t
    by_cases h : |t| ≤ w
    · simp [C,h,abs_le.mp h]
    · simp [C,h,show t ∉ Icc (-w) w from fun ht => h (abs_le.mpr ht)]
  rw [he,fourierCoeff_translate]
  congr 1
  rw [fourierCoeff_eq_intervalIntegral _ _ (-1/2:ℝ)]
  simp only [div_one,one_smul]
  let f := fun t : ℝ => fourier (-k) (t : AddCircle (1:ℝ)) * W i.1 t ^ 2
  have eqI : (∫ t : ℝ in (-1/2:ℝ)..(-1/2+1:ℝ), fourier (-k) (t : AddCircle (1:ℝ)) • g t) =
      ∫ t : ℝ in (-1/2:ℝ)..(-1/2+1:ℝ), (Icc (-w) w).indicator f t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with t ht
    rw [uIoc_of_le (by norm_num)] at ht
    change _ • AddCircle.liftIoc 1 (-1/2:ℝ) C t = _
    rw [AddCircle.liftIoc_coe_apply ht,smul_eq_mul]
    by_cases h : t ∈ Icc (-w) w <;> simp [C,f,h]
  rw [eqI,intervalIntegral.integral_of_le (by norm_num),
    integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
    intervalIntegral.integral_of_le (by dsimp [w] at *; linarith)]
  have hsub : Icc (-w) w ⊆ Ioc (-1/2:ℝ) (-1/2+1) :=
    fun x hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩
  rw [inter_eq_left.mpr hsub]
  exact setIntegral_congr_set Ioc_ae_eq_Icc.symm

def halfIntegral (Z R : ℝ) (q n : ℕ) : ℂ :=
  let h := arcWidth Z R q
  ∫ b : ℝ in -h..h, Complex.exp ((↑(-2*Real.pi*b*n):ℂ)*I) /
    ((Z⁻¹:ℝ)-2*(Real.pi:ℂ)*b*I)^2

private noncomputable def arithmeticAmplitude (q : ℕ) : ℂ :=
  ((moebius q : ℤ):ℂ)/(q.totient:ℂ)

private noncomputable def ramanujanMass (n q : ℕ) : ℂ :=
  arithmeticAmplitude q ^ 2 *
    ∑ a ∈ (range q).filter (fun a => a.Coprime q), rationalPhase n q a

private theorem totient_primeSupport {S : Finset ℕ} (hS : ∀ p∈S, Nat.Prime p) :
    (modulusOf S).totient = ∏ p∈S,(p-1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [modulusOf]
  | insert p S hp ih =>
    have hP := hS p (mem_insert_self ..)
    have hS' q hq := hS q (mem_insert_of_mem hq)
    change (∏ q ∈ insert p S,q).totient = _
    rw [prod_insert hp,prod_insert hp,Nat.totient_mul,Nat.totient_prime hP,← ih hS']
    · rfl
    · apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes hP (hS' q hq)).mpr (fun e => hp (e ▸ hq))

private theorem ramanujanMass_support (n : ℕ) {S : Finset ℕ} (hS : ∀ p∈S, Nat.Prime p) :
    ramanujanMass n (modulusOf S) = (localProduct n S : ℂ) := by
  let q := modulusOf S
  have hF : q.primeFactors = S := Nat.primeFactors_prod hS
  have hsquare : Squarefree q := by
    have hh := Nat.squarefree_prod_primeFactors q
    rw [hF] at hh
    exact hh
  have hμ : (((moebius q:ℤ):ℂ))^2 = 1 := by
    exact_mod_cast moebius_sq_eq_one_of_squarefree hsquare
  have hφ : (q.totient:ℂ) = ∏ p∈S, ((p:ℂ)-1) := by
    rw [show q.totient = ∏ p∈S,(p-1) from totient_primeSupport hS,Nat.cast_prod]
    apply prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (hS p hp).one_le,Nat.cast_one]
  have hR : (∑ a ∈ (range q).filter (fun a => a.Coprime q), rationalPhase n q a) =
      ∏ p∈S, ((if p∣n then (p:ℂ) else 0)-1) := squarefree_ramanujan_sum S hS n
  change arithmeticAmplitude q ^ 2 * _ = _
  rw [arithmeticAmplitude,div_pow,hμ,hR,hφ,← Finset.prod_pow]
  unfold localProduct
  push_cast
  rw [one_div_mul_eq_div,← Finset.prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  by_cases h : p∣n
  · simp [GoldbachDensity.localTerm,h,field]
  · simp [GoldbachDensity.localTerm,h]

private theorem ramanujanMass_nonSquarefree (n : ℕ) {q : ℕ} (h : ¬Squarefree q) :
    ramanujanMass n q = 0 := by
  simp [ramanujanMass,arithmeticAmplitude,moebius_eq_zero_of_not_squarefree h]

private theorem sum_moduli_by_support (n P : ℕ) (I : ℕ → ℂ) :
    (∑ q ∈ Icc 1 P, ramanujanMass n q * I q) =
      ∑ s ∈ (primesThrough P).powerset, if modulusOf s ≤ P then
        (localProduct n s : ℂ)*I (modulusOf s) else 0 := by
  classical
  let T := (Icc 1 P).filter Squarefree
  let U := ((primesThrough P).powerset).filter (fun s => modulusOf s ≤ P)
  have hprime {s : Finset ℕ} (hs : s ∈ U) : ∀ p∈s,Nat.Prime p :=
    fun p hp => (mem_filter.mp ((mem_powerset.mp (mem_filter.mp hs).1) hp)).2
  have hF {s : Finset ℕ} (hs : s ∈ U) : (modulusOf s).primeFactors = s :=
    Nat.primeFactors_prod (hprime hs)
  have heq : T = U.image modulusOf := by
    ext q
    constructor
    · intro h
      obtain ⟨hi,hsq⟩ := mem_filter.mp h
      obtain ⟨hql,hqu⟩ := mem_Icc.mp hi
      have he : modulusOf q.primeFactors = q := Nat.prod_primeFactors_of_squarefree hsq
      refine mem_image.mpr ⟨q.primeFactors,mem_filter.mpr ⟨mem_powerset.mpr ?_,by rwa [he]⟩,he⟩
      intro p hp
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hp).trans hqu)),
        (Nat.mem_primeFactors.mp hp).1⟩
    · intro h
      obtain ⟨s,hs,rfl⟩ := mem_image.mp h
      have hsqp := Nat.squarefree_prod_primeFactors (modulusOf s)
      rw [hF hs] at hsqp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨prod_pos (fun p hp => (hprime hs p hp).pos),
        (mem_filter.mp hs).2⟩,hsqp⟩
  have hinj : Set.InjOn modulusOf (U:Set (Finset ℕ)) := by
    intro s hs t ht he
    exact (hF hs).symm.trans ((congrArg Nat.primeFactors he).trans (hF ht))
  calc
    _ = ∑ q ∈ T, ramanujanMass n q * I q := by
      symm
      apply sum_subset (filter_subset ..)
      intro q hq hnq
      have hs : ¬Squarefree q := fun h => hnq (mem_filter.mpr ⟨hq,h⟩)
      simp [ramanujanMass_nonSquarefree n hs]
    _ = ∑ s ∈ U, ramanujanMass n (modulusOf s) * I (modulusOf s) := by
      rw [heq,sum_image hinj]
    _ = ∑ s ∈ U, (localProduct n s:ℂ)*I (modulusOf s) :=
      sum_congr rfl (fun s hs => by rw [ramanujanMass_support n (hprime hs)])
    _ = _ := sum_filter ..

private theorem fourier_rationalPhase (q a n : ℕ) :
    fourier (-(n:ℤ)) (arcCenter (q,a) : AddCircle (1:ℝ)) = rationalPhase n q a := by
  rw [fourier_coe_apply,rationalPhase,arcCenter]
  push_cast
  congr 1
  ring

private theorem local_integral_majorProfile (X P : ℝ) (q n : ℕ) :
    (∫ t : ℝ in -(arcWidth X P q)..arcWidth X P q,
      fourier (-(n:ℤ)) (t : AddCircle (1:ℝ)) * majorProfile X q t ^ 2) =
      arithmeticAmplitude q ^ 2 * halfIntegral X P q n := by
  unfold halfIntegral
  dsimp only
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [fourier_coe_apply,majorProfile,arithmeticAmplitude,div_pow]
  push_cast
  have hphase : 2*(Real.pi:ℂ)*I*(-(n:ℂ))*t/1 = -2*(Real.pi:ℂ)*t*n*I := by ring
  rw [hphase]
  ring

def model (Z : ℝ) (Q : ℕ) (R : ℕ → ℝ) : AddCircle (1:ℝ) → ℂ :=
  ∑ i ∈ majorArcIndices Q, fun x => (arcTerm Z (R i.1) (majorProfile Z) i x)^2

def spectrum (Z : ℝ) (Q : ℕ) (R : ℕ → ℝ) (n : ℕ) : ℂ :=
  ∑ s ∈ supports Q, (localProduct n s : ℂ) * halfIntegral Z (R (modulusOf s)) (modulusOf s) n

lemma term_mem {Z : ℝ} (R : ℕ → ℝ) (hZ : 0 < Z) (i : ℕ × ℕ) :
    MemLp (fun x => (arcTerm Z (R i.1) (majorProfile Z) i x)^2) 2 haarAddCircle := by
  let F := arcTerm Z (R i.1) (majorProfile Z) i
  have hF : MemLp F ⊤ haarAddCircle :=
    arcTerm_memLp Z (R i.1) (majorProfile Z) i (majorProfile_continuous hZ _) _
  have hF' : MemLp F 2 haarAddCircle :=
    arcTerm_memLp Z (R i.1) (majorProfile Z) i (majorProfile_continuous hZ _) _
  simpa only [F,pow_two] using (hF.fun_mul hF' : MemLp (fun t => F t * F t) 2 haarAddCircle)

lemma model_mem {Z : ℝ} (Q : ℕ) (R : ℕ → ℝ) (hZ : 0 < Z) :
    MemLp (model Z Q R) 2 haarAddCircle :=
  by
    unfold model
    rw [show (∑ i ∈ majorArcIndices Q, fun x => (arcTerm Z (R i.1) (majorProfile Z) i x)^2) =
      fun x => ∑ i ∈ majorArcIndices Q, (arcTerm Z (R i.1) (majorProfile Z) i x)^2 by
        funext x; simp only [Finset.sum_apply] ]
    exact memLp_finsetSum (majorArcIndices Q) (fun i _ => term_mem R hZ i)

theorem model_coeff {Z : ℝ} {Q : ℕ} {R : ℕ → ℝ} (hZ : 0 < Z)
    (hw : ∀ q : ℕ, 0 < q → q ≤ Q → 0 < arcWidth Z (R q) q ∧ arcWidth Z (R q) q < 1/2)
    (n : ℕ) : fourierCoeff (model Z Q R) (n:ℤ) = spectrum Z Q R n := by
  let F : ℕ × ℕ → AddCircle (1:ℝ) → ℂ :=
    fun i x => (arcTerm Z (R i.1) (majorProfile Z) i x)^2
  have hi (i : ℕ × ℕ) : Integrable (F i) haarAddCircle :=
    (term_mem R hZ i).integrable (by norm_num)
  rw [model,fourierCoeff.sum _ _ (fun i _ => hi i),Finset.sum_apply,sum_arcIndices]
  unfold spectrum supports
  rw [sum_filter]
  apply Eq.trans _ (sum_moduli_by_support n Q (fun q => halfIntegral Z (R q) q n))
  apply sum_congr rfl
  intro q hq
  have hh := hw q (mem_Icc.mp hq).1 (mem_Icc.mp hq).2
  have he (a : ℕ) :
      fourierCoeff (F (q,a)) (n:ℤ) =
        rationalPhase n q a * (arithmeticAmplitude q^2 * halfIntegral Z (R q) q n) := by
    unfold F
    rw [arcTerm_square_coeff Z (R q) _ (q,a) hh.1.le hh.2,fourier_rationalPhase]
    rw [local_integral_majorProfile]
  change (∑ a ∈ (range q).filter (fun a => a.Coprime q), fourierCoeff (F (q,a)) (n:ℤ)) = _
  simp_rw [he]
  rw [← sum_mul,ramanujanMass]
  ring

lemma card_units (q : ℕ) : ((range q).filter (fun a => a.Coprime q)).card = q.totient := by
  simpa only [Nat.coprime_comm] using (Nat.totient_eq_card_coprime q).symm

theorem mu_upper {Q : ℕ} (hQ : 3 ≤ Q) :
    (∑ q ∈ Icc 1 Q, (moebius q:ℝ)^2 / q.totient) ≤ 2*(Real.log Q + 1) := by
  have he := sum_moduli_by_support 0 Q (fun _ => 1)
  have hk : ∑ q ∈ Icc 1 Q, (moebius q:ℝ)^2 / q.totient =
      ∑ s ∈ supports Q, localProduct 0 s := by
    apply Complex.ofReal_injective
    rw [supports,sum_filter,Complex.ofReal_sum,Complex.ofReal_sum]
    push_cast
    simp only [apply_ite Complex.ofReal,Complex.ofReal_zero]
    simp only [mul_one] at he
    apply Eq.trans _ he
    apply sum_congr rfl
    intro q hq
    have ht : (q.totient:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Nat.totient_pos.mpr (mem_Icc.mp hq).1).ne'
    simp [ramanujanMass,arithmeticAmplitude,rationalPhase,card_units]
    field_simp
  rw [hk]
  exact (sum_le_sum (fun _ _ => le_abs_self _)).trans (ramanujan_abs 0 hQ)

end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open Real GoldbachDensityTransfer Multiplicity

def scale (Y : ℝ) := 27/50*Y

lemma profile_left : 1569/10000 * exp (25/54) ≤ 1/4 := by
  have h := exp_bound' (x:=25/54) (by norm_num) (by norm_num) (n:=6) (by decide)
  norm_num [sum_range_succ,Nat.factorial] at h
  linarith

lemma profile_right : 1569/10000 * exp (50/27) ≤ 1 := by
  have h := exp_bound' (x:=25/27) (by norm_num) (by norm_num) (n:=8) (by decide)
  norm_num [sum_range_succ,Nat.factorial] at h
  rw [show (50:ℝ)/27 = 25/27+25/27 by norm_num, Real.exp_add]
  have hr : exp (25/27) ≤ 25243/10000 := by linarith
  nlinarith [mul_self_le_mul_self (exp_pos _).le hr]

theorem profile_min {t : ℝ} (hl : 1/4 ≤ t) (hu : t ≤ 1) :
    1569/10000 ≤ t * exp (-t * (50/27)) := by
  let a := (1-t)*4/3
  let b := (4*t-1)/3
  have ha : 0 ≤ a := by unfold a; linarith
  have hb : 0 ≤ b := by unfold b; linarith
  have hs : a + b = 1 := by unfold a b; ring
  have hc := convexOn_exp.2 (Set.mem_univ ((25:ℝ)/54)) (Set.mem_univ ((50:ℝ)/27)) ha hb hs
  simp only [smul_eq_mul] at hc
  rw [show a*(25/54)+b*(50/27) = t*(50/27) by unfold a b; ring] at hc
  rw [neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  have h₁ := mul_le_mul_of_nonneg_left profile_left ha
  have h₂ := mul_le_mul_of_nonneg_left profile_right hb
  have ht : a/4+b = t := by unfold a b; ring
  linarith only [h₁,h₂,ht,hc]

lemma scaled_min {Y y : ℝ} (hy : 0 < Y) (hl : Y/4 ≤ y) (hu : y ≤ Y) :
    (1569/10000)*Y ≤ y * exp (-y / scale Y) := by
  have hh := profile_min (t:=y/Y) ((le_div_iff₀ hy).mpr (by linarith))
    ((div_le_iff₀ hy).mpr (by linarith))
  apply (mul_le_mul_of_nonneg_right hh hy.le).trans_eq
  rw [show -(y/Y)*(50/27) = -y/scale Y by unfold scale; ring]
  field_simp

lemma log_square_small {Y : ℝ} (hy : 0 < Y) (hl : 42 ≤ log Y) :
    4*√Y*log Y^2 ≤ Y/100000 := by
  have ht : 0 ≤ log Y := by linarith
  have ha : log Y ≤ 42 * exp ((log Y-42)/4) := by
    linarith [Real.add_one_le_exp ((log Y-42)/4)]
  have he : 1000000000 ≤ exp 21 := by
    rw [show (21:ℝ) = (21:ℕ)* (1:ℝ) by norm_num,exp_nat_mul]
    exact (show (1000000000:ℝ) ≤ (27/10)^21 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)
  have hh : exp ((log Y-42)/4)^2 * exp 21 = √Y := by
    rw [sq,← exp_add,← exp_add,show (log Y-42)/4+(log Y-42)/4+21 = log Y/2 by ring,
      Real.sqrt_eq_rpow,Real.rpow_def_of_pos hy]
    ring_nf
  have hu := mul_le_mul_of_nonneg_left he (sq_nonneg (exp ((log Y-42)/4)))
  rw [hh] at hu
  have hc : 400000 * log Y^2 ≤ √Y := by
    linarith [pow_le_pow_left₀ ht ha 2, sq_nonneg (exp ((log Y-42)/4))]
  linarith [mul_le_mul_of_nonneg_left hc (sqrt_nonneg Y),sq_sqrt hy.le]

theorem shell_range {Y : ℝ} {n : ℕ} (hy : ((4*10^18:ℕ):ℝ) ≤ Y) (h : n ∈ window Y) :
    Y/4 ≤ (n:ℝ) ∧ (n:ℝ) ≤ Y ∧ 1 ≤ n ∧ Even n ∧ missing n := by
  obtain ⟨hi,h4,he,hm⟩ := mem_filter.mp h
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  have hp := (Nat.cast_nonneg _).trans hy
  exact ⟨(Nat.lt_of_floor_lt hl).le,(Nat.cast_le.mpr hu).trans (Nat.floor_le hp),by omega,he,hm⟩

theorem pp_loss {Y : ℝ} {n : ℕ} (hy : ((4*10^18:ℕ):ℝ) ≤ Y) (h : n ∈ window Y) :
    ‖((exp (-(n:ℝ)/scale Y)*mangoldtConvolution n:ℝ):ℂ)‖ ≤ Y/100000 := by
  obtain ⟨_,hu,h1,_,hm⟩ := shell_range hy h
  have ht : 1 ≤ (n:ℝ) := by exact_mod_cast h1
  have hp : 0 < (n:ℝ) := by linarith
  have hy' : 0 < Y := hp.trans_le hu
  have he : Multiplicity.reps n = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hx
    obtain ⟨hi,ha,hb⟩ := mem_filter.mp hx
    exact hm ⟨p,n-p,ha,hb,(Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))).symm⟩
  have h0 : 0 ≤ mangoldtConvolution n := by
    apply sum_nonneg
    intro k _
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
  have hx : exp (-(n:ℝ)/scale Y) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (by unfold scale; positivity))
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply (mul_le_of_le_one_left h0 hx).trans
  have hb := convolution_bound n h1
  rw [he,card_empty,Nat.cast_zero,zero_mul,add_zero,powers] at hb
  have hl := Real.log_nonneg ht
  have hh : 2 * (Chebyshev.psi n - Chebyshev.theta n) * log n ≤ 4*√(n:ℝ)*log n^2 := by
    linarith [mul_le_mul_of_nonneg_right (Chebyshev.psi_sub_theta_le ht) hl]
  apply (hb.trans hh).trans
  apply le_trans _ (log_square_small hy' (large_log hy))
  exact mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hu) (by norm_num))
    (pow_le_pow_left₀ hl (Real.log_le_log hp hu) 2) (by positivity) (by positivity)

end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open GoldbachDensityCircle GoldbachDensityTransfer Real

/-- The only restrictions needed to lower-bound the model coefficients. -/
structure GoodArcs (Y : ℝ) (Q : ℕ) (R : ℕ → ℝ) : Prop where
  large : 38000 ≤ Q
  wide : ∀ q : ℕ, 0 < q → q ≤ Q →
    8 * (log Q + 1) / scale Y ≤ arcWidth (scale Y) (R q) q
  small : ∀ q : ℕ, 0 < q → q ≤ Q → arcWidth (scale Y) (R q) q < 1/2

lemma arc_pos {Y : ℝ} {Q : ℕ} {R : ℕ → ℝ} (hy : 0 < Y) (g : GoodArcs Y Q R)
    (q : ℕ) (hq : 0 < q) (hq' : q ≤ Q) :
    0 < arcWidth (scale Y) (R q) q := by
  have hl := Real.log_natCast_nonneg Q
  apply lt_of_lt_of_le _ (g.wide q hq hq')
  unfold scale
  positivity

def prof (Z : ℝ) (n : ℕ) := (n:ℝ)*exp (-(n:ℝ)/Z)

lemma single_tail {Y : ℝ} {Q n q : ℕ} {R : ℕ → ℝ} (hy : 0 < Y)
    (g : GoodArcs Y Q R) (hn : 0 < n) (hq : 0 < q) (hq' : q ≤ Q) :
    ‖halfIntegral (scale Y) (R q) q n - (prof (scale Y) n:ℂ)‖ ≤
      ((2/((2*π)^2))/(8 * (log Q + 1) / scale Y)) := by
  have hz : 0 < scale Y := by unfold scale; positivity
  have hh := arch_tail (inv_pos.mpr hz) (Nat.cast_pos.mpr hn) (arc_pos hy g q hq hq')
  have hv : (n:ℂ)*Complex.exp ((-((scale Y)⁻¹:ℝ):ℂ)*n) = (prof (scale Y) n:ℂ) := by
    unfold prof
    push_cast
    congr 2
    ring
  simp only [Complex.ofReal_natCast] at hh
  rw [hv] at hh
  apply hh.trans
  have hl := Real.log_natCast_nonneg Q
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (g.wide q hq hq')

lemma beta_cost {Y : ℝ} {Q : ℕ} (hy : 0 < Y) :
    2*(log Q+1)*((2/((2*π)^2))/(8 * (log Q + 1) / scale Y)) ≤ 6850/1000000*Y := by
  have hl : 0 < log Q+1 := by linarith [Real.log_natCast_nonneg Q]
  have hp : 0 < π := Real.pi_pos
  have h : (314/100:ℝ)^2 ≤ π^2 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.pi_gt_d2]) 2
  calc
    _ = (54/(800*π^2))*Y := by unfold scale; field_simp; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hy.le
      rw [div_le_iff₀ (by positivity)]
      linarith

theorem spectrum_error {Y : ℝ} {Q n : ℕ} {R : ℕ → ℝ} (hy : 0 < Y)
    (g : GoodArcs Y Q R) (hn : 0 < n) :
    ‖spectrum (scale Y) Q R n - ((truncatedSingular n Q * prof (scale Y) n:ℝ):ℂ)‖ ≤
      6850/1000000*Y := by
  let Z := scale Y
  let B := (2/((2*π)^2))/(8*(log Q+1)/Z)
  have hB : 0 ≤ B := by
    have hl := Real.log_natCast_nonneg Q
    unfold B Z scale
    positivity
  have hlarge := g.large
  have ht : truncatedSingular n Q = ∑ s ∈ supports Q, localProduct n s :=
    (sum_filter ..).symm
  rw [spectrum,ht,sum_mul,Complex.ofReal_sum,← sum_sub_distrib]
  apply (norm_sum_le ..).trans
  apply le_trans _ ((mul_le_mul_of_nonneg_right (ramanujan_abs n (by omega : 3 ≤ Q)) hB).trans
    (beta_cost hy))
  rw [sum_mul]
  apply sum_le_sum
  intro s h
  obtain ⟨hs,hq⟩ := mem_filter.mp h
  have hp := mod_pos (show primeSet (primesThrough Q) from fun p h => (mem_filter.mp h).2) hs
  rw [Complex.ofReal_mul,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (single_tail hy g hn hp hq) (abs_nonneg _)

theorem spectrum_floor {Y : ℝ} {Q n : ℕ} {R : ℕ → ℝ}
    (hy : ((4*10^18:ℕ):ℝ) ≤ Y) (g : GoodArcs Y Q R) (h : n ∈ window Y) :
    20001/100000*Y ≤ ‖spectrum (scale Y) Q R n‖ := by
  have hp : 0 < Y := lt_of_lt_of_le (by norm_num) hy
  obtain ⟨hl,hu,h1,he,_⟩ := shell_range hy h
  have hmain := mul_le_mul (singular_numeric he g.large) (scaled_min hp hl hu)
    (by positivity) ((by norm_num : (0:ℝ) ≤ 13195/10000).trans (singular_numeric he g.large))
  have hs := (norm_sub_norm_le ((truncatedSingular n Q * prof (scale Y) n:ℝ):ℂ)
    (spectrum (scale Y) Q R n)).trans ((norm_sub_rev ..).le.trans (spectrum_error hp g h1))
  rw [Complex.norm_real,Real.norm_eq_abs] at hs
  have ha := le_abs_self (truncatedSingular n Q * prof (scale Y) n)
  unfold prof at ha hs
  linarith only [hp,hmain,hs,ha]

theorem coefficient_gap {Y : ℝ} {Q n : ℕ} {R : ℕ → ℝ}
    (hy : ((4*10^18:ℕ):ℝ) ≤ Y) (g : GoodArcs Y Q R) (h : n ∈ window Y) :
    Y/5 ≤ ‖((exp (-(n:ℝ)/scale Y)*mangoldtConvolution n:ℝ):ℂ) - spectrum (scale Y) Q R n‖ := by
  rw [norm_sub_rev]
  apply le_trans _ (norm_sub_norm_le ..)
  linarith only [spectrum_floor hy g h,pp_loss hy h]

end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open MeasureTheory AddCircle GoldbachDensityCircle GoldbachDensityTransfer Real
open scoped Topology
private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def F (Z : ℝ) := positiveFrequencySeries (mangoldtWeight Z)

def errorWave (Z : ℝ) (Q : ℕ) (R : ℕ → ℝ) (t : AddCircle (1:ℝ)) :=
  F Z t ^ 2 - model Z Q R t

def energy (Z : ℝ) (Q : ℕ) (R : ℕ → ℝ) :=
  ∫ t, ‖errorWave Z Q R t‖^2 ∂haarAddCircle

lemma scale_ge {Y : ℝ} (hy : ((4*10^18:ℕ):ℝ) ≤ Y) : 1 ≤ scale Y := by
  unfold scale
  norm_num at hy
  linarith

lemma F_mem {Z : ℝ} (hz : 1 ≤ Z) :
    MemLp (fun t => F Z t ^ 2) 2 haarAddCircle := by
  have hc : Continuous (F Z) := series_continuous (mangoldtWeight_summable hz)
  exact (hc.pow 2).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma error_mem {Z : ℝ} (hz : 1 ≤ Z) (Q : ℕ) (R : ℕ → ℝ) :
    MemLp (errorWave Z Q R) 2 haarAddCircle :=
  (F_mem hz).sub (model_mem Q R (by linarith))

theorem error_coeff {Y : ℝ} {Q : ℕ} {R : ℕ → ℝ}
    (hy : ((4*10^18:ℕ):ℝ) ≤ Y) (g : GoodArcs Y Q R) (n : ℕ) :
    fourierCoeff (errorWave (scale Y) Q R) (n:ℤ) =
      ((exp (-(n:ℝ)/scale Y)*mangoldtConvolution n:ℝ):ℂ) - spectrum (scale Y) Q R n := by
  have hp : 0 < Y := lt_of_lt_of_le (by norm_num) hy
  have hz := scale_ge hy
  have hz' : 0 < scale Y := by linarith
  have hm := model_coeff hz' (fun q hq hq' => ⟨arc_pos hp g q hq hq',g.small q hq hq'⟩) n
  have hf : fourierCoeff (fun t => F (scale Y) t ^ 2) (n:ℤ) =
      ((exp (-(n:ℝ)/scale Y)*mangoldtConvolution n:ℝ):ℂ) :=
    mangoldt_series_coefficient hz n
  rw [← hm,← hf]
  simp only [fourierCoeff,errorWave,smul_sub]
  exact integral_sub ((F_mem hz).integrable (by norm_num) |>.fourier_smul _)
    ((model_mem Q R hz').integrable (by norm_num) |>.fourier_smul _)

/-- Every missing even integer incurs at least Y²/25 units of energy. -/
theorem energy_charge {Y : ℝ} {Q : ℕ} {R : ℕ → ℝ}
    (hy : ((4*10^18:ℕ):ℝ) ≤ Y) (g : GoodArcs Y Q R) :
    (E Y - E (Y/4)) * (Y/5)^2 ≤ energy (scale Y) Q R := by
  have hp := (Nat.cast_nonneg _).trans hy
  rw [shell_identity hp,← nsmul_eq_mul,← sum_const]
  apply le_trans _ (nat_fourier_bessel (window Y) _ (error_mem (scale_ge hy) Q R))
  apply sum_le_sum
  intro n hn
  rw [error_coeff hy g]
  exact pow_le_pow_left₀ (by positivity) (coefficient_gap hy g hn) 2

def volumeScale (Z : ℝ) := Z^2 * √Z * (log Z)^3

lemma rescale {Y : ℝ} (hy : ((4*10^18:ℕ):ℝ) ≤ Y) :
    27/100 * volumeScale (scale Y) ≤
      145/100*√Y*log Y^3 * (Y/5)^2 := by
  have hy' : 0 < Y := lt_of_lt_of_le (by norm_num) hy
  have hz := scale_ge hy
  have hle : scale Y ≤ Y := by unfold scale; linarith
  have hs : √(scale Y) ≤ 735/1000*√Y := by
    rw [scale,Real.sqrt_mul (by norm_num)]
    apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
    rw [Real.sqrt_le_iff]
    norm_num
  have hl := pow_le_pow_left₀ (Real.log_nonneg hz)
    (Real.log_le_log (by linarith : 0 < scale Y) hle) 3
  unfold volumeScale
  have hlog : 0 ≤ log Y := Real.log_nonneg (hz.trans hle)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left hs (sq_nonneg (scale Y))) hl
      (pow_nonneg (Real.log_nonneg hz) _) (by positivity))
        (by norm_num : (0:ℝ) ≤ 27/100)).trans (by
          unfold scale
          linarith only [show 0 ≤ Y^2*√Y*(log Y)^3 by positivity])

theorem shell_from_energy {Y : ℝ} {Q : ℕ} {R : ℕ → ℝ}
    (hy : ((4*10^18:ℕ):ℝ) ≤ Y) (g : GoodArcs Y Q R)
    (he : energy (scale Y) Q R ≤ 27/100 * volumeScale (scale Y)) :
    E Y - E (Y/4) ≤ 145/100*√Y*log Y^3 := by
  have hp : 0 < Y := lt_of_lt_of_le (by norm_num) hy
  exact le_of_mul_le_mul_right ((energy_charge hy g).trans (he.trans (rescale hy))) (by positivity)

end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

/- Based on GrhGoldbachExceptionDensity by subfish-zhou, revision
   944da691d2d02f918c8112399310a7a406da20d1, Apache-2.0. -/
open ArithmeticFunction MeasureTheory Real AddCircle GoldbachDensityCircle
open scoped Topology Interval
private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

/-- The full profile integral with the factor 2π retained. -/
lemma profile_integral {Z : ℝ} (hz : 0 < Z) {q : ℕ} (hq : 0 < q) (h : ℝ) :
    (q.totient:ℝ) * (∫ b : ℝ in -h..h, ‖majorProfile Z q b‖^2) =
      ((moebius q:ℝ)^2/q.totient) * (Z/π * arctan (2*π*Z*h)) := by
  let c := ((moebius q:ℝ)/q.totient)^2 * Z / (2*π)
  let A := 2*π*Z
  let f := fun b : ℝ => (1+(A*b)^2)⁻¹
  have hφ : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hdiff (b : ℝ) : HasDerivAt (fun x : ℝ => arctan (A*x)) (A*f b) b := by
    convert (hasDerivAt_arctan (A*b)).comp b ((hasDerivAt_id b).const_mul A) using 1
    · rfl
    · dsimp [f]; ring
  have hf : Continuous f := (continuous_const.add ((continuous_const.mul continuous_id).pow 2)).inv₀
    (fun b => ne_of_gt (by positivity : 0 < 1+(A*b)^2))
  have hpoint (b : ℝ) : ‖majorProfile Z q b‖^2 = c*(A*f b) := by
    let z := ((Z⁻¹:ℝ):ℂ)-2*(π:ℂ)*(b:ℂ)*Complex.I
    have hs : ‖z‖^2 = (Z⁻¹)^2 + (2*π*b)^2 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      simp [z,Complex.mul_re,Complex.mul_im]
      ring
    have ha : 1+(A*b)^2 = Z^2 * ‖z‖^2 := by rw [hs]; unfold A; field_simp
    have hμ : ‖((moebius q:ℤ):ℂ)‖^2 = (moebius q:ℝ)^2 := by
      rcases moebius_eq_or q with e|e|e <;> norm_num [e]
    change ‖((moebius q:ℤ):ℂ)/(q.totient:ℂ)/z‖^2 = _
    rw [norm_div,norm_div,Complex.norm_natCast,div_pow,div_pow,hμ]
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr (phase_den_ne hz b)
    dsimp [c,f]
    rw [ha]
    unfold A
    field_simp
  simp_rw [hpoint]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun b => arctan (A*b)) (fun b _ => hdiff b) ((continuous_const.mul hf).intervalIntegrable ..),
    mul_neg, arctan_neg]
  dsimp only [A,c]
  field_simp
  ring

def V (Z R : ℝ) (Q : ℕ) := arcModel Z R Q (majorProfile Z)
def mask (Z : ℝ) (P : ℕ) := arcModel Z P P (fun _ _ => 1)

theorem V_mass {Z R : ℝ} {Q : ℕ} (hz : 0 < Z) (hr : 0 ≤ R) (hd : 2*R*Q < Z) :
    (∫ x, ‖V Z R Q x‖^2 ∂haarAddCircle) =
    ∑ q ∈ Icc 1 Q, ((moebius q:ℝ)^2/q.totient) * (Z/π * arctan (2*π*Z*arcWidth Z R q)) := by
  rw [V,arcModel_energy _ _ _ _ (majorProfile_continuous hz) hz hr hd,sum_arcIndices]
  apply sum_congr rfl
  intro q hq
  simp only [sum_const,nsmul_eq_mul,card_units]
  exact profile_integral hz (mem_Icc.mp hq).1 _

theorem V_upper {Z R : ℝ} {Q : ℕ} (hz : 0 < Z) (hr : 0 ≤ R) (hd : 2*R*Q < Z) (hq : 3 ≤ Q) :
    (∫ x, ‖V Z R Q x‖^2 ∂haarAddCircle) ≤ Z*(Real.log Q + 1) := by
  rw [V_mass hz hr hd]
  apply le_trans _ ((mul_le_mul_of_nonneg_right (mu_upper hq)
    (by positivity : 0 ≤ Z/2)).trans_eq (by ring))
  rw [sum_mul]
  apply sum_le_sum
  intro q _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (mul_le_mul_of_nonneg_left (arctan_lt_pi_div_two _).le
    (by positivity : 0 ≤ Z/π)).trans_eq
  field_simp

theorem V_lower {Z : ℝ} {P : ℕ} (hz : 0 < Z) (hd : 2*(P:ℝ)*P < Z) :
    (44/100*Z)*log ((P:ℝ)+1) ≤ ∫ x, ‖V Z P P x‖^2 ∂haarAddCircle := by
  rw [V_mass hz (Nat.cast_nonneg _) hd]
  apply (mul_le_mul_of_nonneg_left (subtraction P) (by positivity : 0 ≤ 44/100*Z)).trans
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  rw [mul_comm (44/100*Z)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hp : 0 < (q:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hq).1
  have hu : (q:ℝ) ≤ P := Nat.cast_le.mpr (mem_Icc.mp hq).2
  have hh : 2*π ≤ 2*π*Z*arcWidth Z P q := by
    unfold arcWidth
    field_simp
    linarith
  have hi := arctan_le_self (by positivity : 0 ≤ (2*π)⁻¹)
  rw [arctan_inv_of_pos (by positivity)] at hi
  have hπ : (2*π)⁻¹ ≤ 6/100*π := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith [pi_gt_three]
  have ha : 44/100*π ≤ arctan (2*π*Z*arcWidth Z P q) := by
    linarith [arctan_mono hh]
  apply le_trans _ (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ Z/π))
  exact le_of_eq (by field_simp)

theorem mask_upper {Z : ℝ} {P : ℕ} (hz : 0 < Z) (hd : 2*(P:ℝ)*P < Z) :
    (∫ x, ‖mask Z P x‖^2 ∂haarAddCircle) ≤ 2*(P:ℝ)^2/Z := by
  rw [mask,arcModel_energy _ _ _ _ (fun _ => continuous_const) hz (Nat.cast_nonneg _) hd,
    sum_arcIndices]
  apply le_trans (b:=∑ _q ∈ Icc 1 P, 2*(P:ℝ)/Z)
  · apply sum_le_sum
    intro q hq
    have hp : 0 < (q:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hq).1
    simp only [norm_one,one_pow,intervalIntegral.integral_const,smul_eq_mul,mul_one,sum_const,
      nsmul_eq_mul,card_units]
    have ht : (q.totient:ℝ) ≤ q := Nat.cast_le.mpr (Nat.totient_le q)
    have hw : 0 ≤ arcWidth Z P q := by unfold arcWidth; positivity
    apply (mul_le_mul_of_nonneg_right ht (by linarith : 0 ≤ arcWidth Z P q - -arcWidth Z P q)).trans_eq
    unfold arcWidth
    field_simp
    ring
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
  simp
  exact le_of_eq (by ring)

end
end PrimePairSieve.Shell
