import Mathlib

open MeasureTheory Finset intervalIntegral
open scoped Interval BigOperators

private theorem abelError (c : ℕ → ℂ) (f : ℝ → ℂ) (u : ℂ) (a b B D : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hB : 0 ≤ B)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hf' : ContinuousOn (deriv f) (Set.Icc a b))
    (hD : ∀ t ∈ Set.Icc a b, ‖deriv f t‖ ≤ D)
    (hS : ∀ t ∈ Set.Icc a b, ‖(∑ n ∈ Icc 0 ⌊t⌋₊, c n) - u * (t : ℂ)‖ ≤ B) :
    ‖(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * c n) - (∫ t in a..b, f t * u)‖ ≤
      ‖f b‖ * B + ‖f a‖ * B + (b-a) * (D * B) := by
  let S (t : ℝ) : ℂ := ∑ n ∈ Icc 0 ⌊t⌋₊, c n
  have hdf : IntegrableOn (deriv f) (Set.Icc a b) := hf'.integrableOn_Icc
  have hsum := sum_mul_eq_sub_sub_integral_mul c ha hab hf hdf
  have hlin (x : ℝ) : HasDerivAt (fun t : ℝ => u * (t : ℂ)) u x := by
    simpa using Complex.ofRealCLM.hasDerivAt.const_mul u (x := x)
  have hip := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := f) (v := fun t : ℝ => u * (t : ℂ)) (v' := fun _ => u)
    (fun t ht => (hf t (Set.uIcc_of_le hab ▸ ht)).hasDerivAt) (fun t _ => hlin t)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hdf) intervalIntegrable_const
  have iS : IntervalIntegrable (fun t => deriv f t * S t) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (integrableOn_mul_sum_Icc c ha hdf)
  have iL : IntervalIntegrable (fun t : ℝ => deriv f t * (u * (t:ℂ))) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((hf'.mul (continuousOn_const.mul Complex.continuous_ofReal.continuousOn)).integrableOn_Icc)
  let R (t : ℝ) := S t - u * t
  have eqn : (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * c n) - (∫ t in a..b, f t * u) =
      f b * R b - f a * R a - ∫ t in a..b, deriv f t * R t := by
    dsimp only [R, S]
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub iS iL, hsum, hip, intervalIntegral.integral_of_le hab]
    rw [intervalIntegral.integral_of_le hab]
    ring
  rw [eqn]
  have hbS := hS b ⟨hab, le_rfl⟩
  have haS := hS a ⟨le_rfl, hab⟩
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
  · simp only [norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hbS (norm_nonneg _)) (mul_le_mul_of_nonneg_left haS (norm_nonneg _))
  · calc
      _ ≤ (D*B)*|b-a| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro t ht
        have hm : t ∈ Set.Icc a b := Set.Ioc_subset_Icc_self (Set.uIoc_of_le hab ▸ ht)
        rw [norm_mul]
        exact mul_le_mul (hD t hm) (hS t hm) (norm_nonneg _) ((norm_nonneg _).trans (hD t hm))
      _ = _ := by rw [abs_of_nonneg (sub_nonneg.mpr hab), mul_comm]



private noncomputable def wfun (k : ℝ) (s : ℂ) (x : ℝ) : ℂ :=
  (1-(k:ℂ)*(x:ℂ))*(x:ℂ)^(-s)

private noncomputable def wder (k : ℝ) (s : ℂ) (x : ℝ) : ℂ :=
  -(k:ℂ)*(x:ℂ)^(-s) + (1-(k:ℂ)*(x:ℂ))*(-s)*(x:ℂ)^(-s-1)

private theorem wfun_deriv (k : ℝ) (s : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (wfun k s) (wder k s x) x := by
  have hz : (x:ℂ) ∈ Complex.slitPlane := Or.inl hx
  have hh := ((hasDerivAt_const (x:ℂ) (1:ℂ)).sub ((hasDerivAt_id (x:ℂ)).const_mul (k:ℂ))).mul
    ((hasDerivAt_id (x:ℂ)).cpow_const (c := -s) hz)
  convert hh.comp_ofReal using 1
  · rfl
  · simp [wder]; ring

private theorem wder_cont (k : ℝ) (s : ℂ) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (wder k s) x := by
  have hz : (x:ℂ) ∈ Complex.slitPlane := Or.inl hx
  have cp (a : ℂ) : ContinuousAt (fun y : ℝ => (y:ℂ)^a) x :=
    ((Complex.hasStrictDerivAt_cpow_const (c := a) hz).hasDerivAt.continuousAt).comp Complex.continuous_ofReal.continuousAt
  unfold wder
  exact (continuousAt_const.mul (cp _)).add (((continuousAt_const.sub (continuousAt_const.mul
    Complex.continuous_ofReal.continuousAt)).mul continuousAt_const).mul (cp _))

private theorem weight_bounds {k x : ℝ} {s : ℂ} (hk : 0 ≤ k) (hk' : k ≤ 1/2)
    (hx : 1 ≤ x) (hx' : x ≤ 2) (hs : 0 ≤ s.re) :
    ‖wfun k s x‖ ≤ 1-k*x ∧ ‖wder k s x‖ ≤ k+‖s‖ := by
  have hx0 : 0 < x := by linarith
  have hw : 0 ≤ 1-k*x := by nlinarith [mul_nonneg hk (sub_nonneg.mpr hx')]
  have hpow {a : ℂ} (ha : a.re ≤ 0) : ‖(x:ℂ)^a‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx ha
  have hfac : ‖1-(k:ℂ)*(x:ℂ)‖ = 1-k*x := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
  have hpk := hpow (a := -s) (by simpa using hs)
  have hpk' := hpow (a := -s-1) (by simp; linarith)
  constructor
  · unfold wfun
    rw [norm_mul,hfac]
    simpa using mul_le_mul_of_nonneg_left hpk hw
  · unfold wder
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hk]
      simpa using mul_le_mul_of_nonneg_left hpk hk
    · rw [norm_mul, norm_mul, hfac, norm_neg]
      calc
        _ ≤ ((1-k*x)*‖s‖)*1 := mul_le_mul_of_nonneg_left hpk' (by positivity)
        _ ≤ ‖s‖ := by nlinarith [mul_nonneg (mul_nonneg hk hx0.le) (norm_nonneg s)]

private theorem actOnWeights (c : ℕ → ℂ) (u : ℂ) {X k B : ℝ} {s : ℂ} (hX : 1 ≤ X)
    (hk : 0 ≤ k) (hk' : k ≤ 1/2) (hs : 0 ≤ s.re) (hB : 0 ≤ B)
    (hS : ∀ t ∈ Set.Icc X (2*X), ‖(∑ n ∈ Icc 0 ⌊t⌋₊, c n) - u * (t : ℂ)‖ ≤ B) :
    ‖(∑ n ∈ Ioc ⌊X⌋₊ ⌊2*X⌋₊, wfun k s (n / X) * c n) -
      ((X : ℂ)*(∫ x : ℝ in 1..2, wfun k s x))*u‖ ≤ B*(2+‖s‖) := by
  have hX0 : 0 < X := by linarith
  have hXX : X ≤ 2*X := by linarith
  let f (x : ℝ) := wfun k s (x/X)
  let D (x : ℝ) : ℂ := (1/X : ℝ) • wder k s (x/X)
  have ratio (t : ℝ) (ht : t ∈ Set.Icc X (2*X)) : 1 ≤ t/X ∧ t/X ≤ 2 :=
    ⟨(le_div_iff₀ hX0).mpr (by simpa using ht.1), (div_le_iff₀ hX0).mpr ht.2⟩
  have hder (t : ℝ) (ht : t ∈ Set.Icc X (2*X)) : HasDerivAt f (D t) t :=
    (wfun_deriv k s (lt_of_lt_of_le zero_lt_one (ratio t ht).1)).scomp (h := fun y : ℝ => y / X) t ((hasDerivAt_id t).div_const X)
  have hcont : ContinuousOn D (Set.Icc X (2*X)) := by
    intro t ht
    exact ((show ContinuousAt (fun _ : ℝ => (1/X:ℝ)) t from continuousAt_const).smul ((wder_cont k s (lt_of_lt_of_le zero_lt_one (ratio t ht).1)).comp (f := fun y : ℝ => y / X)
      (continuousAt_id.div_const X))).continuousWithinAt
  have hfc : ContinuousOn (deriv f) (Set.Icc X (2*X)) :=
    hcont.congr (fun t ht => (hder t ht).deriv)
  have hbnd (t : ℝ) (ht : t ∈ Set.Icc X (2*X)) : ‖deriv f t‖ ≤ (k+‖s‖)/X := by
    rw [(hder t ht).deriv]
    dsimp only [D]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1/X)]
    have := (weight_bounds hk hk' (ratio t ht).1 (ratio t ht).2 hs).2
    convert mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 1/X) using 1 <;> ring
  have hb := abelError c f u X (2*X) B ((k+‖s‖)/X) hX0.le hXX hB
    (fun t ht => (hder t ht).differentiableAt) hfc hbnd hS
  have hi : (∫ t in X..2*X, f t * u) = ((X:ℂ)*(∫ x : ℝ in 1..2, wfun k s x))*u := by
    rw [intervalIntegral.integral_mul_const]
    dsimp only [f]
    rw [intervalIntegral.integral_comp_div (wfun k s) hX0.ne']
    simp [hX0.ne', Algebra.smul_def]
  rw [hi] at hb
  apply hb.trans
  have hwb : ‖f (2*X)‖ ≤ 1-k*2 := by simpa [f,hX0.ne'] using
    (weight_bounds hk hk' (x := 2) (by norm_num) le_rfl hs).1
  have hwa : ‖f X‖ ≤ 1-k*1 := by simpa [f,hX0.ne'] using
    (weight_bounds hk hk' (x := 1) le_rfl (by norm_num) hs).1
  calc
    _ ≤ (1-k*2)*B + (1-k*1)*B + (2*X-X)*((k+‖s‖)/X*B) := by gcongr
    _ ≤ _ := by field_simp; nlinarith [mul_nonneg (mul_nonneg hk hB) hX0.le]



open Finset ArithmeticFunction

private theorem dyadicPowers {p i j : ℕ} {X : ℝ} (hp : p.Prime)
    (ha : X < ((p^i : ℕ) : ℝ)) (hb : ((p^j : ℕ) : ℝ) ≤ 2*X) :
    j ≤ i := by
  by_contra! h
  have step : 2*p^i ≤ p^j := calc
    _ ≤ p*p^i := Nat.mul_le_mul_right _ hp.two_le
    _ = p^(i+1) := by rw [pow_succ, mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right hp.pos h
  have hstep : 2*((p^i:ℕ):ℝ) ≤ ((p^j:ℕ):ℝ) := by exact_mod_cast step
  linarith

private theorem deleteBad (N : ℕ) (hN : 0 < N) (X : ℝ) (hX : 1 ≤ X) (F : ℕ → ℂ)
    (bound : ∀ n ∈ Ioc ⌊X⌋₊ ⌊2*X⌋₊, ‖F n‖ ≤ vonMangoldt n) :
    ‖(∑ n ∈ Ioc ⌊X⌋₊ ⌊2*X⌋₊, (if n.Coprime N then F n else 0)) -
      ∑ n ∈ Ioc ⌊X⌋₊ ⌊2*X⌋₊, F n‖ ≤ (N.primeFactors.card : ℝ)*Real.log (2*X) := by
  classical
  let T := Ioc ⌊X⌋₊ ⌊2*X⌋₊
  let B := T.filter (fun n => ¬ n.Coprime N ∧ IsPrimePow n)
  have real_mem {n : ℕ} (hn : n ∈ T) : X < n ∧ (n:ℝ) ≤ 2*X :=
    ⟨Nat.lt_of_floor_lt (mem_Ioc.mp hn).1, (Nat.le_floor_iff (by linarith)).mp (mem_Ioc.mp hn).2⟩
  have hbcard : B.card ≤ N.primeFactors.card := by
    refine card_le_card_of_injOn Nat.minFac ?_ ?_
    · intro n hn
      obtain ⟨ht, hnC, hnP⟩ := mem_filter.mp hn
      have hp := Nat.minFac_prime hnP.ne_one
      apply Nat.mem_primeFactors.mpr
      refine ⟨hp, ?_, hN.ne'⟩
      by_contra h
      apply hnC
      rw [← hnP.minFac_pow_factorization_eq]
      exact Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.mpr h)
    · intro n hn m hm heq
      obtain ⟨ht, _, hnP⟩ := mem_filter.mp hn
      obtain ⟨ht', _, hmP⟩ := mem_filter.mp hm
      let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hnP.ne_one
      have en : p^(n.factorization p) = n := hnP.minFac_pow_factorization_eq
      have em : p^(m.factorization p) = m := by simpa [p,heq] using hmP.minFac_pow_factorization_eq
      have hnr := real_mem ht
      have hmr := real_mem ht'
      rw [← en] at hnr
      rw [← em] at hmr
      have he := Nat.le_antisymm (dyadicPowers hp hmr.1 hnr.2) (dyadicPowers hp hnr.1 hmr.2)
      exact en.symm.trans ((congrArg (p^·) he).trans em)
  have diff : (∑ n ∈ T, (if n.Coprime N then F n else 0)) - ∑ n ∈ T, F n =
      - ∑ n ∈ B, F n := by
    rw [← sum_sub_distrib, ← sum_neg_distrib, sum_filter]
    apply sum_congr rfl
    intro n hn
    by_cases hc : n.Coprime N
    · simp [hc] <;> split <;> simp_all
    by_cases hp : IsPrimePow n
    · simp [hc,hp]
    have hnz := vonMangoldt_eq_zero_iff.mpr hp
    have hnF := bound n hn
    have hF : F n = 0 := norm_le_zero_iff.mp (hnz ▸ hnF)
    simp [hc,hp,hF]
  rw [diff,norm_neg]
  calc
    _ ≤ ∑ n ∈ B, ‖F n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ B, Real.log (2*X) := by
      refine sum_le_sum fun n hn => ?_
      have ht := (mem_filter.mp hn).1
      exact (bound n ht).trans (vonMangoldt_le_log.trans
        (Real.log_le_log (by have := (real_mem ht).1; linarith) (real_mem ht).2))
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      gcongr
      · exact Real.log_nonneg (by linarith)


private noncomputable def charWeight (N d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d)
    (X k : ℝ) (s : ℂ) : ℂ :=
  ∑ n ∈ Ioc ⌊X⌋₊ ⌊2*X⌋₊, if n.Coprime N then
    wfun k s (n/X) * ((vonMangoldt n : ℂ)*χ (n:ZMod d)) else 0

private noncomputable def dyMain (X k : ℝ) (s : ℂ) : ℂ :=
  (X:ℂ)*(∫ x : ℝ in 1..2, wfun k s x)

private noncomputable def dyErr (C : ℝ) (N d : ℕ) (X : ℝ) (s : ℂ) : ℝ :=
  C*Real.sqrt (2*X)*(Real.log (4*(d:ℝ)*X))^2*(2+‖s‖)+(N.primeFactors.card:ℝ)*Real.log (2*X)

private theorem charWeightBound {N d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hN : 0 < N) (C : ℝ) (hC : 0 ≤ C)
    (H : ∀ x : ℝ, 1 ≤ x → ‖(∑ n ∈ Icc 1 ⌊x⌋₊, (vonMangoldt n:ℂ)*χ (n:ZMod d))-
      (if χ=1 then (x:ℂ) else 0)‖ ≤ C*Real.sqrt x*(Real.log (2*(d:ℝ)*x))^2)
    {X k : ℝ} {s : ℂ} (hX : 1 ≤ X) (hk : 0 ≤ k) (hk' : k ≤ 1/2) (hs : 0 ≤ s.re) :
    ‖charWeight N d χ X k s - (if χ=1 then dyMain X k s else 0)‖ ≤ dyErr C N d X s := by
  classical
  let c (n : ℕ) := (vonMangoldt n:ℂ)*χ (n:ZMod d)
  let F (n : ℕ) := wfun k s (n/X)*c n
  let u : ℂ := if χ=1 then 1 else 0
  let B := C*Real.sqrt (2*X)*(Real.log (4*(d:ℝ)*X))^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hX0 : 0 < X := by linarith
  have hd : (1:ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hS (t : ℝ) (ht : t ∈ Set.Icc X (2*X)) :
      ‖(∑ n ∈ Icc 0 ⌊t⌋₊, c n) - u * t‖ ≤ B := by
    have ht1 := hX.trans ht.1
    have hsum : (∑ n ∈ Icc 0 ⌊t⌋₊, c n) = ∑ n ∈ Icc 1 ⌊t⌋₊, c n := by
      rw [← Finset.sum_subset (s₁ := Icc 1 ⌊t⌋₊) (s₂ := Icc 0 ⌊t⌋₊) (f := c) (Finset.Icc_subset_Icc_left (by decide : 0 ≤ 1))]
      intro n hn hn'
      have : n=0 := by simp only [mem_Icc] at hn hn'; omega
      simp [this,c]
    rw [hsum]
    have hu : u*(t:ℂ) = if χ=1 then (t:ℂ) else 0 := by by_cases h : χ=1 <;> simp [u,h]
    rw [hu]
    apply (H t ht1).trans
    have hlog := Real.log_nonneg (show 1 ≤ 2*(d:ℝ)*t by nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr ht1)])
    have hlog' : Real.log (2*(d:ℝ)*t) ≤ Real.log (4*(d:ℝ)*X) := by
      apply Real.log_le_log (by positivity)
      nlinarith [mul_nonneg (show 0 ≤ (d:ℝ) by positivity) (sub_nonneg.mpr ht.2)]
    dsimp only [B]
    gcongr <;> first | exact ht.2 | exact hlog'
  have hab := actOnWeights c u hX hk hk' hs hB hS
  have hdel := deleteBad N hN X hX F (by
    intro n hn
    have h1 := Nat.lt_of_floor_lt (mem_Ioc.mp hn).1
    have h2 := (Nat.le_floor_iff (by linarith : 0 ≤ 2*X)).mp (mem_Ioc.mp hn).2
    have ha : 1 ≤ (n:ℝ)/X := (le_div_iff₀ hX0).mpr (by simpa using h1.le)
    have hb : (n:ℝ)/X ≤ 2 := (div_le_iff₀ hX0).mpr h2
    have hw := (weight_bounds hk hk' ha hb hs).1
    have hw' : ‖wfun k s (n/X)‖ ≤ 1 := hw.trans (by nlinarith [mul_nonneg hk (zero_le_one.trans ha)])
    dsimp only [F,c]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
    calc
      _ ≤ 1*(vonMangoldt n*1) := by gcongr; exact χ.norm_le_one _
      _ = _ := by ring)
  have hu : dyMain X k s*u = if χ=1 then dyMain X k s else 0 := by by_cases h : χ=1 <;> simp [u,h]
  rw [← hu]
  calc
    _ ≤ ‖charWeight N d χ X k s - ∑ n ∈ Ioc ⌊X⌋₊ ⌊2*X⌋₊, F n‖ +
        ‖(∑ n ∈ Ioc ⌊X⌋₊ ⌊2*X⌋₊, F n) - dyMain X k s*u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by simpa [charWeight,F,c,dyMain,dyErr,B,add_comm] using add_le_add hdel hab



open Finset

private theorem pairOrtho {N d : ℕ} [NeZero d] (hd : d ∣ N) (S T : Finset ℕ) (F G : ℕ → ℂ) :
    (∑ m ∈ S, ∑ n ∈ T, if (m*n).Coprime N ∧ d ∣ m+n then F m*G n else 0) * (d.totient : ℂ) =
      ∑ χ : DirichletCharacter ℂ d, χ (-1 : ZMod d) *
        (∑ m ∈ S, if m.Coprime N then F m * χ⁻¹ (m:ZMod d) else 0) *
        (∑ n ∈ T, if n.Coprime N then G n * χ (n:ZMod d) else 0) := by
  classical
  simp only [Finset.mul_sum, Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := T) (t := S)]
  rw [Finset.sum_comm (s := univ) (t := S)]
  apply sum_congr rfl
  intro m hm
  rw [Finset.sum_comm (s := univ) (t := T)]
  apply sum_congr rfl
  intro n hn
  by_cases hcm : m.Coprime N
  · by_cases hcn : n.Coprime N
    · have hmn := hcm.mul_left hcn
      simp only [if_pos hcm,if_pos hcn,hmn,true_and]
      have hm' : IsUnit (m:ZMod d) := (ZMod.isUnit_iff_coprime _ _).mpr (hcm.of_dvd_right hd)
      have hi (χ : DirichletCharacter ℂ d) : χ⁻¹ (m:ZMod d) = χ ((m:ZMod d)⁻¹) := by
        rw [MulChar.inv_apply]
        obtain ⟨v,hv⟩ := hm'
        rw [← hv, Ring.inverse_unit, ZMod.inv_coe_unit]
      have hsum := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hm' (-(n:ZMod d))
      have hcond : (m:ZMod d) = -(n:ZMod d) ↔ d ∣ m+n := by
        rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
      calc
        _ = (F m*G n) * (if (m:ZMod d) = -(n:ZMod d) then (d.totient:ℂ) else 0) := by
          by_cases h : d ∣ m+n <;> simp [h,hcond,show (m*n).gcd N = 1 from hmn]
        _ = _ := by
          rw [← hsum, Finset.mul_sum]
          apply sum_congr rfl
          intro χ hχ
          rw [hi, ← neg_one_mul (n:ZMod d), map_mul]
          ring
    · have hmn : ¬(m*n).Coprime N := fun h => hcn (Nat.coprime_mul_iff_left.mp h).2
      simp [hcn,hmn]
  · have hmn : ¬(m*n).Coprime N := fun h => hcm (Nat.coprime_mul_iff_left.mp h).1
    simp [hcm,hmn]



open Finset

private theorem charAverage {ι : Type*} [Fintype ι] [One ι] [DecidableEq ι]
    (F G U : ι → ℂ) (M L : ℂ) (E T : ℝ)
    (hF : ∀ i, ‖F i - (if i = 1 then M else 0)‖ ≤ E)
    (hG : ∀ i, ‖G i - (if i = 1 then L else 0)‖ ≤ T)
    (hU : ∀ i, ‖U i‖ ≤ 1) (hU1 : U 1 = 1) :
    ‖(∑ i, U i * F i * G i) - M*L‖ ≤
      ‖M‖*T + ‖L‖*E + (Fintype.card ι:ℝ)*E*T := by
  classical
  have h1 : ‖F 1 - M‖ ≤ E := by simpa using hF 1
  have h2 : ‖G 1 - L‖ ≤ T := by simpa using hG 1
  have he := (norm_nonneg _).trans h1
  have ht := (norm_nonneg _).trans h2
  have localBound (i : ι) : ‖U i * F i * G i - (if i=1 then M*L else 0)‖ ≤
      (if i=1 then ‖M‖*T+‖L‖*E else 0) + E*T := by
    by_cases hi : i=1
    · subst i
      simp [hU1]
      have iden : F 1 * G 1 - M*L = M*(G 1-L) + L*(F 1-M) + (F 1-M)*(G 1-L) := by ring
      rw [iden]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
      · simp only [norm_mul]
        gcongr
      · rw [norm_mul]
        gcongr
    · simp only [if_neg hi,sub_zero,zero_add,norm_mul]
      have hf' : ‖F i‖ ≤ E := by simpa [hi] using hF i
      have hg' : ‖G i‖ ≤ T := by simpa [hi] using hG i
      calc
        _ ≤ 1*E*T := by gcongr; exact hU i
        _ = _ := by ring
  have cent : (∑ i : ι, if i=1 then M*L else 0) = M*L := by simp
  calc
    _ = ‖∑ i, (U i * F i * G i - if i=1 then M*L else 0)‖ := by rw [sum_sub_distrib, cent]
    _ ≤ ∑ i, ‖U i * F i * G i - (if i=1 then M*L else 0)‖ := norm_sum_le _ _
    _ ≤ ∑ i : ι, ((if i=1 then ‖M‖*T+‖L‖*E else 0) + E*T) := sum_le_sum fun i _ => localBound i
    _ = _ := by simp [sum_add_distrib, mul_assoc]

private theorem progressionPairBound : (by
  classical
  exact
    let W := fun (X k : ℝ) (s : ℂ) (n : ℕ) =>
      (ArithmeticFunction.vonMangoldt n : ℂ) * (1-(k : ℂ)*(n : ℂ)/(X : ℂ)) * ((n : ℂ)/(X : ℂ))^(-s)
    let I := fun (k : ℝ) (s : ℂ) => ∫ x : ℝ in (1 : ℝ)..2, (1-(k : ℂ)*(x : ℂ))*(x : ℂ)^(-s)
    let M := fun (X k : ℝ) (s : ℂ) => (X : ℂ)*I k s
    let E := fun (C : ℝ) (N d : ℕ) (X : ℝ) (s : ℂ) =>
      C*Real.sqrt (2*X)*(Real.log (4*(d : ℝ)*X))^2*(2+‖s‖) +
        (N.primeFactors.card : ℝ)*Real.log (2*X)
    let psi := fun (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (x : ℝ) =>
      ∑ n ∈ Finset.Icc 1 (Nat.floor x), (ArithmeticFunction.vonMangoldt n : ℂ)*χ (n : ZMod d)
    let P := fun (N d : ℕ) (X Y k l : ℝ) (s t : ℂ) =>
      ∑ m ∈ Finset.Ioc (Nat.floor X) (Nat.floor (2*X)),
        ∑ n ∈ Finset.Ioc (Nat.floor Y) (Nat.floor (2*Y)),
          if (m*n).Coprime N ∧ d ∣ m+n then W X k s m*W Y l t n else 0
    ∀ (N d : ℕ) [NeZero d], 0 < N → d ∣ N → ∀ C : ℝ, 0 ≤ C →
      (∀ (χ : DirichletCharacter ℂ d) (x : ℝ), 1 ≤ x →
        ‖psi d χ x-(if χ=1 then (x : ℂ) else 0)‖ ≤ C*Real.sqrt x*(Real.log (2*(d : ℝ)*x))^2) →
      ∀ (X Y k l : ℝ), 1 ≤ X → 1 ≤ Y → 0 ≤ k → k ≤ 1/2 → 0 ≤ l → l ≤ 1/2 →
        ∀ (s t : ℂ), 0 ≤ s.re → 0 ≤ t.re →
        let Eₛ := E C N d X s
        let Eₜ := E C N d Y t
        ‖P N d X Y k l s t-M X k s*M Y l t/(d.totient : ℂ)‖ ≤
          (‖M X k s‖*Eₜ+‖M Y l t‖*Eₛ)/(d.totient : ℝ)+Eₛ*Eₜ) := by
  classical
  intro W I M E psi P N d inst hN hd C hC H X Y k l hX hY hk hk' hl hl' s t hs ht Es Et
  let Φ := d.totient
  have hφn : 0 < Φ := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hφ : 0 < (Φ:ℝ) := by exact_mod_cast hφn
  let V (Z b : ℝ) (z : ℂ) (n : ℕ) := wfun b z (n/Z) * (vonMangoldt n:ℂ)
  have hW (Z b : ℝ) (z : ℂ) (n : ℕ) : W Z b z n = V Z b z n := by
    dsimp only [W,V,wfun]
    push_cast
    ring
  have hForm (χ : DirichletCharacter ℂ d) (Z b : ℝ) (z : ℂ) :
      (∑ n ∈ Ioc ⌊Z⌋₊ ⌊2*Z⌋₊, if n.Coprime N then V Z b z n*χ (n:ZMod d) else 0) =
        charWeight N d χ Z b z := by
    unfold charWeight
    apply sum_congr rfl
    intro n hn
    by_cases h : n.Coprime N <;> simp [h,V,mul_assoc]
  have hEq : P N d X Y k l s t * (Φ:ℂ) =
      ∑ χ : DirichletCharacter ℂ d, χ (-1:ZMod d) * charWeight N d χ⁻¹ X k s * charWeight N d χ Y l t := by
    dsimp only [P]
    simp_rw [hW]
    simpa only [hForm] using pairOrtho hd (Ioc ⌊X⌋₊ ⌊2*X⌋₊) (Ioc ⌊Y⌋₊ ⌊2*Y⌋₊) (V X k s) (V Y l t)
  have hb := charAverage (fun χ : DirichletCharacter ℂ d => charWeight N d χ⁻¹ X k s)
    (fun χ => charWeight N d χ Y l t) (fun χ => χ (-1:ZMod d))
    (dyMain X k s) (dyMain Y l t) Es Et
    (fun χ => by simpa only [inv_eq_one,Es,E,dyErr] using charWeightBound χ⁻¹ hN C hC (H χ⁻¹) hX hk hk' hs)
    (fun χ => charWeightBound χ hN C hC (H χ) hY hl hl' ht)
    (fun χ => χ.norm_le_one _) (MulChar.one_apply (isUnit_one.neg))
  rw [← hEq] at hb
  have hcard : Fintype.card (DirichletCharacter ℂ d) = Φ := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
  rw [hcard] at hb
  change ‖P N d X Y k l s t - dyMain X k s * dyMain Y l t / (Φ:ℂ)‖ ≤
    (‖dyMain X k s‖*Et + ‖dyMain Y l t‖*Es)/(Φ:ℝ)+Es*Et
  have hφc : (Φ:ℂ) ≠ 0 := by exact_mod_cast hφn.ne'
  rw [sub_div' hφc, norm_div]
  simp only [Complex.norm_natCast]
  apply (div_le_iff₀ hφ).mpr
  convert hb using 1 <;> field_simp <;> ring




open scoped BigOperators
open Finset ArithmeticFunction

private theorem modulusCancellation (q : ℕ) :
    (∑ d ∈ q.divisors, ((moebius (q/d) : ℤ) : ℂ)) = if q = 1 then 1 else 0 := by
  rw [Nat.sum_div_divisors q (fun k => ((moebius k : ℤ) : ℂ))]
  have h : ∑ d ∈ q.divisors, moebius d = if q = 1 then 1 else 0 := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  push_cast [← Int.cast_sum] 
  rw [h]
  split <;> simp

private theorem massSum (J : Finset ℕ) (hJ : 1 ∈ J) (P : ℕ → ℂ)
    (M : ℂ) (A B : ℝ) (hP : ∀ q ∈ J, ∀ d ∈ q.divisors,
      ‖P d - M / (d.totient : ℂ)‖ ≤ A / (d.totient : ℝ) + B) :
    ‖(∑ q ∈ J, ∑ d ∈ q.divisors, (d.totient : ℂ) *
      ((moebius (q/d) : ℤ) : ℂ) * P d) - M‖ ≤
      (∑ q ∈ J, (q.divisors.card : ℝ)) * A + (∑ q ∈ J, (q : ℝ)) * B := by
  classical
  let μc (n : ℕ) : ℂ := (moebius n : ℤ)
  have main : (∑ q ∈ J, ∑ d ∈ q.divisors, μc (q/d) * M) = M := by
    simp_rw [← Finset.sum_mul]
    simp [μc, modulusCancellation, hJ]
  have splitM : (∑ q ∈ J, ∑ d ∈ q.divisors, (d.totient : ℂ) *
      μc (q/d) * P d) - M =
      ∑ q ∈ J, ∑ d ∈ q.divisors, μc (q/d) *
        ((d.totient : ℂ) * (P d - M / (d.totient : ℂ))) := by
    conv_lhs => rhs; rw [← main]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have ht : (d.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_mem_divisors hd)).ne'
    field_simp

  change ‖(∑ q ∈ J, ∑ d ∈ q.divisors, (d.totient : ℂ) * μc (q/d) * P d) - M‖ ≤ _
  rw [splitM, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => ?_)
  have sumPhi : (∑ d ∈ q.divisors, (d.totient : ℝ)) = q := by exact_mod_cast Nat.sum_totient q
  have budget : (∑ d ∈ q.divisors, (A + (d.totient : ℝ)*B)) =
      (q.divisors.card : ℝ)*A + q*B := by simp [Finset.sum_add_distrib, ← Finset.sum_mul, sumPhi]
  rw [← budget]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  have ht : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_mem_divisors hd)
  have mu : ‖μc (q/d)‖ ≤ 1 := by
    simp only [μc, Complex.norm_intCast]
    exact_mod_cast (abs_moebius_le_one (n := q / d))
  rw [norm_mul]
  calc
    _ ≤ 1 * ‖(d.totient : ℂ) * (P d - M / (d.totient : ℂ))‖ := by gcongr
    _ = (d.totient : ℝ) * ‖P d - M / (d.totient : ℂ)‖ := by simp
    _ ≤ (d.totient : ℝ) * (A / (d.totient : ℝ) + B) := by gcongr; exact hP q hq d hd
    _ = _ := by field_simp

theorem Conjectures.Goldbach.AlpogeRoutePostGrhSmallConductorMass : (by
  classical
  exact
    let W := fun (X k : ℝ) (s : ℂ) (n : ℕ) =>
      (ArithmeticFunction.vonMangoldt n : ℂ) * (1-(k : ℂ)*(n : ℂ)/(X : ℂ)) * ((n : ℂ)/(X : ℂ))^(-s)
    let I := fun (k : ℝ) (s : ℂ) => ∫ x : ℝ in (1 : ℝ)..2, (1-(k : ℂ)*(x : ℂ))*(x : ℂ)^(-s)
    let M := fun (X k : ℝ) (s : ℂ) => (X : ℂ)*I k s
    let E := fun (C : ℝ) (N d : ℕ) (X : ℝ) (s : ℂ) =>
      C*Real.sqrt (2*X)*(Real.log (4*(d : ℝ)*X))^2*(2+‖s‖) +
        (N.primeFactors.card : ℝ)*Real.log (2*X)
    let psi := fun (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (x : ℝ) =>
      ∑ n ∈ Finset.Icc 1 (Nat.floor x), (ArithmeticFunction.vonMangoldt n : ℂ)*χ (n : ZMod d)
    let P := fun (N d : ℕ) (X Y k l : ℝ) (s t : ℂ) =>
      ∑ m ∈ Finset.Ioc (Nat.floor X) (Nat.floor (2*X)),
        ∑ n ∈ Finset.Ioc (Nat.floor Y) (Nat.floor (2*Y)),
          if (m*n).Coprime N ∧ d ∣ m+n then W X k s m*W Y l t n else 0
    ∀ (N Q : ℕ), 0 < N → 1 ≤ Q → ∀ C : ℝ, 0 ≤ C →
      (∀ (d : ℕ) [NeZero d], d ∣ N → d ≤ Q → ∀ (χ : DirichletCharacter ℂ d) (x : ℝ), 1 ≤ x →
        ‖psi d χ x-(if χ=1 then (x : ℂ) else 0)‖ ≤ C*Real.sqrt x*(Real.log (2*(d : ℝ)*x))^2) →
      ∀ (X Y k l : ℝ), 1 ≤ X → 1 ≤ Y → 0 ≤ k → k ≤ 1/2 → 0 ≤ l → l ≤ 1/2 →
        ∀ (s t : ℂ), 0 ≤ s.re → 0 ≤ t.re →
        let J := N.divisors.filter (fun q => q ≤ Q)
        let A := ∑ q ∈ J, ∑ d ∈ q.divisors,
          (d.totient : ℂ)*((ArithmeticFunction.moebius (q/d) : ℤ) : ℂ)*P N d X Y k l s t
        let Eₛ := E C N Q X s
        let Eₜ := E C N Q Y t
        ‖A-M X k s*M Y l t‖ ≤
          (∑ q ∈ J, (q.divisors.card : ℝ))*(‖M X k s‖*Eₜ+‖M Y l t‖*Eₛ) +
            (∑ q ∈ J, (q : ℝ))*Eₛ*Eₜ) := by
  classical
  intro W I M E psi P N Q hN hQ C hC H X Y k l hX hY hk hk' hl hl' s t hs ht J A Es Et
  have monoE (d : ℕ) (hd : 0 < d) (hdQ : d ≤ Q) (Z : ℝ) (hZ : 1 ≤ Z) (u : ℂ) :
      0 ≤ E C N d Z u ∧ E C N d Z u ≤ E C N Q Z u := by
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hr : (d:ℝ) ≤ Q := by exact_mod_cast hdQ
    have hzlog := Real.log_nonneg (show 1 ≤ 4*(d:ℝ)*Z by nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (sub_nonneg.mpr hZ)])
    have hlog : Real.log (4*(d:ℝ)*Z) ≤ Real.log (4*(Q:ℝ)*Z) := by
      apply Real.log_le_log (by positivity)
      gcongr
    have hlog' := Real.log_nonneg (show 1 ≤ 2*Z by linarith)
    dsimp only [E]
    constructor
    · positivity
    · gcongr
  have hJ1 : 1 ∈ J := Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hN.ne', hQ⟩
  change ‖(∑ q ∈ J, ∑ d ∈ q.divisors, (d.totient : ℂ) * ((moebius (q/d) : ℤ) : ℂ) *
    P N d X Y k l s t) - M X k s * M Y l t‖ ≤ _
  rw [mul_assoc (∑ q ∈ J, (q:ℝ))]
  apply massSum J hJ1
  intro q hq d hd
  have hqm := Finset.mem_filter.mp (show q ∈ N.divisors.filter (fun q => q ≤ Q) from hq)
  have hdp := Nat.pos_of_mem_divisors hd
  have hdQ := (Nat.le_of_dvd (Nat.pos_of_mem_divisors hqm.1) (Nat.dvd_of_mem_divisors hd)).trans hqm.2
  have hdN := dvd_trans (Nat.dvd_of_mem_divisors hd) (Nat.dvd_of_mem_divisors hqm.1)
  let : NeZero d := ⟨hdp.ne'⟩
  have hpair := progressionPairBound N d hN hdN C hC (H d hdN hdQ) X Y k l hX hY hk hk' hl hl' s t hs ht
  change ‖P N d X Y k l s t - M X k s * M Y l t / (d.totient : ℂ)‖ ≤
    (‖M X k s‖*E C N d Y t+‖M Y l t‖*E C N d X s)/(d.totient : ℝ)+
      E C N d X s*E C N d Y t at hpair
  have hx := monoE d hdp hdQ X hX s
  have hy := monoE d hdp hdQ Y hY t
  apply hpair.trans
  dsimp only [Es, Et]
  gcongr <;> first | exact hx.1 | exact hx.2 | exact hy.1 | exact hy.2 | exact hx.1.trans hx.2 | exact hy.1.trans hy.2 | positivity

