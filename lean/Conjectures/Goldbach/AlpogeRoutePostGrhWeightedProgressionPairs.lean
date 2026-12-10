import Mathlib

open Complex Set MeasureTheory
open scoped Interval

namespace GoldbachWeightedProgressions
noncomputable section

def weight (k : ℝ) (s : ℂ) (x : ℝ) : ℂ := (1 - (k : ℂ) * (x : ℂ)) * (x : ℂ) ^ (-s)

def mainTerm (X k : ℝ) (s : ℂ) : ℂ := (X : ℂ) * ∫ x : ℝ in (1 : ℝ)..2, weight k s x

def window (X : ℝ) : Finset ℕ := Finset.Ioc (Nat.floor X) (Nat.floor (2 * X))

private def weightDeriv (k : ℝ) (s : ℂ) (x : ℝ) : ℂ :=
  -(k : ℂ) * (x : ℂ) ^ (-s) + (1 - (k : ℂ) * (x : ℂ)) * (-s) * (x : ℂ) ^ (-s - 1)

private theorem weight_hasDerivAt (k : ℝ) (s : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (weight k s) (weightDeriv k s x) x := by
  have hp : HasDerivAt (fun z : ℂ => z ^ (-s)) ((-s) * (x : ℂ) ^ (-s - 1)) (x : ℂ) := by
    simpa only [id, mul_one] using
      (hasDerivAt_id (x : ℂ)).cpow_const (c := -s) (ofReal_mem_slitPlane.mpr hx)
  have hlin : HasDerivAt (fun z : ℂ => 1 - (k : ℂ) * z) (-(k : ℂ)) (x : ℂ) := by
    simpa [Pi.sub_def, id] using
      (hasDerivAt_const (x : ℂ) (1 : ℂ)).sub ((hasDerivAt_id (x : ℂ)).const_mul (k : ℂ))
  unfold weight weightDeriv
  simpa only [Pi.mul_def, mul_assoc] using hlin.comp_ofReal.mul hp.comp_ofReal

private theorem weightDeriv_cont (k : ℝ) (s : ℂ) : ContinuousOn (weightDeriv k s) (Ioi 0) := by
  intro x hx
  have hpow (a : ℂ) : ContinuousAt (fun t : ℝ => (t : ℂ) ^ a) x :=
    continuous_ofReal.continuousAt.cpow continuousAt_const (ofReal_mem_slitPlane.mpr hx)
  unfold weightDeriv
  exact ((continuousAt_const.mul (hpow _)).add
    (((by fun_prop : Continuous (fun t : ℝ => 1 - (k : ℂ) * (t : ℂ))).continuousAt.mul
      continuousAt_const).mul (hpow _))).continuousWithinAt

private theorem weight_norm_le {k : ℝ} {s : ℂ} {x : ℝ}
    (hk : 0 ≤ k) (hk' : k ≤ 1 / 2) (hs : 0 ≤ s.re) (hx : 1 ≤ x) (hx' : x ≤ 2) :
    ‖weight k s x‖ ≤ 1 - k * x := by
  have hnonneg : 0 ≤ 1 - k * x := by nlinarith [mul_le_mul_of_nonneg_left hx' hk]
  unfold weight
  rw [norm_mul, show 1 - (k : ℂ) * (x : ℂ) = ((1 - k * x : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg,
    norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < x), neg_re]
  exact mul_le_of_le_one_right hnonneg (Real.rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.mpr hs))

private theorem weightDeriv_norm_le {k : ℝ} {s : ℂ} {x : ℝ}
    (hk : 0 ≤ k) (hk' : k ≤ 1 / 2) (hs : 0 ≤ s.re) (hx : 1 ≤ x) (hx' : x ≤ 2) :
    ‖weightDeriv k s x‖ ≤ k + ‖s‖ := by
  have hx0 : 0 < x := by linarith
  have hnonneg : 0 ≤ 1 - k * x := by nlinarith [mul_le_mul_of_nonneg_left hx' hk]
  have hlinear : ‖1 - (k : ℂ) * (x : ℂ)‖ = 1 - k * x := by
    rw [show 1 - (k : ℂ) * (x : ℂ) = ((1 - k * x : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  have hp : ‖(x : ℂ) ^ (-s)‖ ≤ 1 := by
    rw [norm_cpow_eq_rpow_re_of_pos hx0, neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.mpr hs)
  have hp' : ‖(x : ℂ) ^ (-s - 1)‖ ≤ 1 := by
    rw [norm_cpow_eq_rpow_re_of_pos hx0, sub_re, neg_re, one_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  unfold weightDeriv
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hk, hlinear]
  refine add_le_add (mul_le_of_le_one_right hk hp) ?_
  refine (mul_le_of_le_one_right (mul_nonneg hnonneg (norm_nonneg s)) hp').trans ?_
  exact mul_le_of_le_one_left (norm_nonneg s) (sub_le_self _ (mul_nonneg hk hx0.le))

theorem weighted_abel (c : ℕ → ℂ) (a : ℂ) (F X k : ℝ) (s : ℂ)
    (hX : 1 ≤ X) (hk : 0 ≤ k) (hk' : k ≤ 1 / 2) (hs : 0 ≤ s.re) (hF : 0 ≤ F)
    (hprefix : ∀ x ∈ Icc X (2 * X),
      ‖(∑ n ∈ Finset.Icc 0 (Nat.floor x), c n) - a * (x : ℂ)‖ ≤ F) :
    ‖(∑ n ∈ window X, weight k s ((n : ℝ) / X) * c n) - a * mainTerm X k s‖ ≤
      F * (2 + ‖s‖) := by
  let f : ℝ → ℂ := fun x => weight k s (x / X)
  let g : ℝ → ℂ := fun x => ((X⁻¹ : ℝ) : ℂ) * weightDeriv k s (x / X)
  let partialSum : ℝ → ℂ := fun x => ∑ n ∈ Finset.Icc 0 (Nat.floor x), c n
  let error : ℝ → ℂ := fun x => partialSum x - a * (x : ℂ)
  have hpos : 0 < X := by linarith
  have hle : X ≤ 2 * X := by linarith
  have hscale (x : ℝ) (hx : x ∈ Icc X (2 * X)) : x / X ∈ Icc (1 : ℝ) 2 := by
    exact ⟨(le_div_iff₀ hpos).2 (by simpa using hx.1), (div_le_iff₀ hpos).2 hx.2⟩
  have hder (x : ℝ) (hx : x ∈ Icc X (2 * X)) : HasDerivAt f (g x) x := by
    have hp : 0 < x / X := zero_lt_one.trans_le (hscale x hx).1
    simpa only [f, g, id, Function.comp_def, one_div, Complex.real_smul] using
      (weight_hasDerivAt k s hp).scomp x ((hasDerivAt_id x).div_const X)
  have hcont : ContinuousOn f (Icc X (2 * X)) := fun x hx => (hder x hx).continuousAt.continuousWithinAt
  have hgcont : ContinuousOn g (Icc X (2 * X)) := by
    refine continuousOn_const.mul ((weightDeriv_cont k s).comp (by fun_prop) ?_)
    intro x hx
    exact zero_lt_one.trans_le (hscale x hx).1
  have hdcont : ContinuousOn (deriv f) (Icc X (2 * X)) := hgcont.congr fun x hx => (hder x hx).deriv
  have hdi : IntegrableOn (deriv f) (Icc X (2 * X)) := hdcont.integrableOn_Icc
  have hsum := sum_mul_eq_sub_sub_integral_mul (f := f) c hpos.le hle
    (fun x hx => (hder x hx).differentiableAt) hdi
  have hmain : (∫ x in X..2 * X, f x) = mainTerm X k s := by
    unfold f mainTerm
    rw [intervalIntegral.integral_comp_div (weight k s) hpos.ne', div_self hpos.ne',
      mul_div_cancel_right₀ _ hpos.ne', Complex.real_smul]
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := f) (v := fun x : ℝ => (x : ℂ)) (u' := deriv f) (v' := fun _ => (1 : ℂ))
    (by simpa [uIcc_of_le hle] using hcont) (by fun_prop)
    (fun x hx => by
      rw [min_eq_left hle, max_eq_right hle] at hx
      exact (hder x (Ioo_subset_Icc_self hx)).differentiableAt.hasDerivAt)
    (fun x _ => (hasDerivAt_id x).ofReal_comp)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hle).2 hdi) intervalIntegrable_const
  simp only [mul_one, hmain] at hparts
  rw [intervalIntegral.integral_of_le hle] at hparts
  have hS : IntegrableOn (fun x => deriv f x * partialSum x) (Ioc X (2 * X)) :=
    (integrableOn_mul_sum_Icc c hpos.le hdi).mono_set Ioc_subset_Icc_self
  have hR : IntegrableOn (fun x => deriv f x * (x : ℂ)) (Ioc X (2 * X)) :=
    ((hdcont.mul continuous_ofReal.continuousOn).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have he : (∫ x in Ioc X (2 * X), deriv f x * error x) =
      (∫ x in Ioc X (2 * X), deriv f x * partialSum x) - a * (∫ x in Ioc X (2 * X), deriv f x * (x : ℂ)) := by
    have hp (x : ℝ) : deriv f x * error x = deriv f x * partialSum x - a * (deriv f x * (x : ℂ)) := by
      unfold error
      ring
    simp_rw [hp]
    rw [integral_sub hS (hR.const_mul a), integral_const_mul]
  have hab : (∑ n ∈ window X, f n * c n) - a * mainTerm X k s =
      f (2 * X) * error (2 * X) - f X * error X - ∫ x in Ioc X (2 * X), deriv f x * error x := by
    unfold window
    rw [hsum, hparts, he]
    unfold error partialSum
    ring
  have hleft : ‖f X‖ ≤ 1 - k := by
    simpa [f, hpos.ne'] using weight_norm_le hk hk' hs (x := 1) le_rfl (by norm_num)
  have hright : ‖f (2 * X)‖ ≤ 1 - 2 * k := by
    unfold f
    rw [mul_div_cancel_right₀ _ hpos.ne', mul_comm 2 k]
    exact
      weight_norm_le hk hk' hs (x := 2) (by norm_num) le_rfl
  have hnorm (x : ℝ) (hx : x ∈ Icc X (2 * X)) : ‖deriv f x * error x‖ ≤ (k + ‖s‖) / X * F := by
    have hbd := weightDeriv_norm_le hk hk' hs (hscale x hx).1 (hscale x hx).2
    rw [(hder x hx).deriv, norm_mul]
    have hg : ‖g x‖ ≤ (k + ‖s‖) / X := by
      unfold g
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
      calc
        _ ≤ X⁻¹ * (k + ‖s‖) := mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hpos.le)
        _ = _ := (div_eq_inv_mul _ _).symm
    exact mul_le_mul hg (hprefix x hx) (norm_nonneg _) (by positivity)
  have hint : ‖∫ x in Ioc X (2 * X), deriv f x * error x‖ ≤ (k + ‖s‖) * F := by
    rw [← intervalIntegral.integral_of_le hle]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x => deriv f x * error x) (a := X) (b := 2 * X) (C := (k + ‖s‖) / X * F)
      (fun x hx => hnorm x (by rw [uIoc_of_le hle] at hx; exact Ioc_subset_Icc_self hx))
    convert h using 1
    rw [show 2 * X - X = X by ring, abs_of_pos hpos]
    field_simp [hpos.ne']
  change ‖(∑ n ∈ window X, f n * c n) - a * mainTerm X k s‖ ≤ _
  rw [hab]
  have hb1 : ‖f (2 * X) * error (2 * X)‖ ≤ (1 - 2 * k) * F := by
    rw [norm_mul]
    exact mul_le_mul hright (hprefix _ ⟨hle, le_rfl⟩) (norm_nonneg _) (by linarith)
  have hb0 : ‖f X * error X‖ ≤ (1 - k) * F := by
    rw [norm_mul]
    exact mul_le_mul hleft (hprefix _ ⟨le_rfl, hle⟩) (norm_nonneg _) (by linarith)
  calc
    _ ≤ ‖f (2 * X) * error (2 * X)‖ + ‖f X * error X‖ +
        ‖∫ x in Ioc X (2 * X), deriv f x * error x‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (1 - 2 * k) * F + (1 - k) * F + (k + ‖s‖) * F := add_le_add (add_le_add hb1 hb0) hint
    _ ≤ _ := by nlinarith [mul_nonneg hk hF]

end
end GoldbachWeightedProgressions



namespace GoldbachWeightedProgressions
noncomputable section

open ArithmeticFunction

def coefficient (X k : ℝ) (s : ℂ) (n : ℕ) : ℂ :=
  (vonMangoldt n : ℂ) * weight k s ((n : ℝ) / X)

def restrictedWindow (N d : ℕ) (X k : ℝ) (s : ℂ) (χ : DirichletCharacter ℂ d) : ℂ :=
  ∑ n ∈ window X, if n.Coprime N then coefficient X k s n * χ (n : ZMod d) else 0

def windowError (C : ℝ) (N d : ℕ) (X : ℝ) (s : ℂ) : ℝ :=
  C * Real.sqrt (2 * X) * (Real.log (4 * (d : ℝ) * X))^2 * (2 + ‖s‖) +
    (N.primeFactors.card : ℝ) * Real.log (2 * X)

def characterPrefix (d : ℕ) (χ : DirichletCharacter ℂ d) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 (Nat.floor x), (vonMangoldt n : ℂ) * χ (n : ZMod d)

/-- The least common multiple of all powers of primes dividing the ambient modulus, up to the
cutoff, has logarithm at most the number of those primes times the logarithm of the cutoff. -/
private theorem noncoprime_mass (N B : ℕ) (hN : 0 < N) (hB : 0 < B) :
    (∑ n ∈ (Finset.Ioc 0 B).filter (fun n => ¬n.Coprime N), vonMangoldt n) ≤
      (N.primeFactors.card : ℝ) * Real.log (B : ℝ) := by
  classical
  let L := ∏ p ∈ N.primeFactors, p ^ Nat.log p B
  have hpPos (p : ℕ) (hp : p ∈ N.primeFactors) : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
  have hL : L ≠ 0 := (Finset.prod_pos fun p hp => pow_pos (hpPos p hp) _).ne'
  let T := (Finset.Ioc 0 B).filter (fun n => ¬n.Coprime N ∧ vonMangoldt n ≠ 0)
  have he : (∑ n ∈ (Finset.Ioc 0 B).filter (fun n => ¬n.Coprime N), vonMangoldt n) =
      ∑ n ∈ T, vonMangoldt n := by
    simp only [T, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hc : n.Coprime N <;> by_cases hv : vonMangoldt n = 0 <;> simp [hc, hv]
  have hsub : T ⊆ L.divisors := by
    intro n hn
    obtain ⟨hnI, hnN, hnv⟩ := Finset.mem_filter.mp hn
    obtain ⟨p, a, hp, _, hpow⟩ := vonMangoldt_ne_zero_iff.mp hnv
    have hp' : p.Prime := Nat.prime_iff.mpr hp
    have hpdvd : p ∣ N := by
      by_contra hd
      exact hnN (hpow ▸ ((hp'.coprime_iff_not_dvd).mpr hd).pow_left a)
    have hmem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp', hpdvd, hN.ne'⟩
    have ha : a ≤ Nat.log p B := Nat.le_log_of_pow_le hp'.one_lt
      (hpow.symm ▸ (Finset.mem_Ioc.mp hnI).2)
    exact Nat.mem_divisors.mpr ⟨hpow ▸ (pow_dvd_pow p ha).trans
      (Finset.dvd_prod_of_mem (fun q => q ^ Nat.log q B) hmem), hL⟩
  calc
    _ = ∑ n ∈ T, vonMangoldt n := he
    _ ≤ ∑ n ∈ L.divisors, vonMangoldt n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)
    _ = Real.log (L : ℝ) := ArithmeticFunction.vonMangoldt_sum
    _ = ∑ p ∈ N.primeFactors, Real.log ((p ^ Nat.log p B : ℕ) : ℝ) := by
      unfold L
      rw [Nat.cast_prod, Real.log_prod]
      intro p hp
      exact_mod_cast (pow_pos (hpPos p hp) (Nat.log p B)).ne'
    _ ≤ ∑ _p ∈ N.primeFactors, Real.log (B : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      apply Real.log_le_log (by exact_mod_cast pow_pos (hpPos p hp) (Nat.log p B))
      exact_mod_cast Nat.pow_log_le_self p hB.ne'
    _ = _ := by simp [nsmul_eq_mul]

private theorem coefficient_norm_le (X k : ℝ) (s : ℂ) (hX : 1 ≤ X)
    (hk : 0 ≤ k) (hk' : k ≤ 1 / 2) (hs : 0 ≤ s.re) {n : ℕ} (hn : n ∈ window X) :
    ‖coefficient X k s n‖ ≤ vonMangoldt n := by
  have hXpos : 0 < X := by linarith
  have hn' := Finset.mem_Ioc.mp hn
  have hlow : 1 ≤ (n : ℝ) / X := (le_div_iff₀ hXpos).mpr
    (by simpa using ((Nat.floor_lt (show 0 ≤ X by linarith)).mp hn'.1).le)
  have hhi : (n : ℝ) / X ≤ 2 := (div_le_iff₀ hXpos).mpr
    ((Nat.cast_le.mpr hn'.2).trans (Nat.floor_le (by positivity)))
  have hnorm : ‖weight k s ((n : ℝ) / X)‖ ≤ 1 :=
    (weight_norm_le hk hk' hs hlow hhi).trans (sub_le_self _ (mul_nonneg hk (by linarith)))
  unfold coefficient
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
  exact mul_le_of_le_one_right vonMangoldt_nonneg hnorm

theorem character_window (N d : ℕ) [NeZero d] (hN : 0 < N) (C : ℝ) (hC : 0 ≤ C)
    (X k : ℝ) (s : ℂ) (hX : 1 ≤ X) (hk : 0 ≤ k) (hk' : k ≤ 1 / 2) (hs : 0 ≤ s.re)
    (hpsi : ∀ (χ : DirichletCharacter ℂ d) (x : ℝ), 1 ≤ x →
      ‖characterPrefix d χ x - (if χ = 1 then (x : ℂ) else 0)‖ ≤
        C * Real.sqrt x * (Real.log (2 * (d : ℝ) * x))^2)
    (χ : DirichletCharacter ℂ d) :
    ‖restrictedWindow N d X k s χ - (if χ = 1 then mainTerm X k s else 0)‖ ≤
      windowError C N d X s := by
  classical
  let F := C * Real.sqrt (2 * X) * (Real.log (4 * (d : ℝ) * X))^2
  let a : ℂ := if χ = 1 then 1 else 0
  let c (n : ℕ) := (vonMangoldt n : ℂ) * χ (n : ZMod d)
  let total := ∑ n ∈ window X, coefficient X k s n * χ (n : ZMod d)
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hnonneg : 0 ≤ F := by unfold F; positivity
  have hc0 : c 0 = 0 := by simp [c]
  have hprefix (x : ℝ) : (∑ n ∈ Finset.Icc 0 (Nat.floor x), c n) = characterPrefix d χ x := by
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le (Nat.floor x)), Finset.sum_cons, hc0, zero_add]
    have he : Finset.Ioc 0 (Nat.floor x) = Finset.Icc 1 (Nat.floor x) := by
      ext n
      simp [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
    rw [he]
    rfl
  have hpref (x : ℝ) (hx : x ∈ Icc X (2 * X)) :
      ‖(∑ n ∈ Finset.Icc 0 (Nat.floor x), c n) - a * (x : ℂ)‖ ≤ F := by
    rw [hprefix]
    have ha : a * (x : ℂ) = if χ = 1 then (x : ℂ) else 0 := by unfold a; split_ifs <;> simp
    rw [ha]
    have hx' := hX.trans hx.1
    have hD : 0 ≤ 2 * (d : ℝ) := by positivity
    have hL : 0 ≤ Real.log (2 * (d : ℝ) * x) := Real.log_nonneg (by nlinarith [mul_le_mul hd hx' (by norm_num) (by linarith)])
    have harg : 2 * (d : ℝ) * x ≤ 4 * (d : ℝ) * X := by
      nlinarith [mul_le_mul_of_nonneg_left hx.2 hD]
    have hlog := Real.log_le_log (by positivity : 0 < 2 * (d : ℝ) * x) harg
    refine (hpsi χ x hx').trans ?_
    unfold F
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx.2) hC)
      ((sq_le_sq₀ hL (hL.trans hlog)).2 hlog) (sq_nonneg _) (by positivity)
  have hab := weighted_abel c a F X k s hX hk hk' hs hnonneg hpref
  have hform : (∑ n ∈ window X, weight k s ((n : ℝ) / X) * c n) = total := by
    apply Finset.sum_congr rfl
    intro n _
    unfold c coefficient
    ring
  rw [hform] at hab
  let B := Nat.floor (2 * X)
  have h2X : 0 < 2 * X := by linarith
  have hB : 0 < B := Nat.floor_pos.mpr (by linarith)
  have hremove : ‖restrictedWindow N d X k s χ - total‖ ≤
      (N.primeFactors.card : ℝ) * Real.log (2 * X) := by
    unfold restrictedWindow total
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ n ∈ window X, if ¬n.Coprime N then vonMangoldt n else 0 := by
        apply Finset.sum_le_sum
        intro n hn
        change ‖(if n.Coprime N then coefficient X k s n * χ (n : ZMod d) else 0) -
          coefficient X k s n * χ (n : ZMod d)‖ ≤ if ¬n.Coprime N then vonMangoldt n else 0
        by_cases hc : n.Coprime N
        · rw [ite_eq_left hc, ite_eq_right (not_not_intro hc), sub_self, norm_zero]
        simp only [hc, ite_false, zero_sub, norm_neg, norm_mul, not_false_eq_true, ite_true]
        exact (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans
          (coefficient_norm_le X k s hX hk hk' hs hn)
      _ = ∑ n ∈ (window X).filter (fun n => ¬n.Coprime N), vonMangoldt n := by rw [Finset.sum_filter]
      _ ≤ ∑ n ∈ (Finset.Ioc 0 B).filter (fun n => ¬n.Coprime N), vonMangoldt n := by
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hw, hc⟩
        have hh := Finset.mem_Ioc.mp hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt hh.1, hh.2⟩, hc⟩
      _ ≤ _ := (noncoprime_mass N B hN hB).trans (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by exact_mod_cast hB) (Nat.floor_le h2X.le)) (by positivity))
  have ha : a * mainTerm X k s = if χ = 1 then mainTerm X k s else 0 := by
    unfold a
    split_ifs <;> simp
  rw [← ha, ← sub_add_sub_cancel (restrictedWindow N d X k s χ) total]
  exact (norm_add_le _ _).trans ((add_le_add hremove hab).trans_eq (by unfold windowError F; ring))

end
end GoldbachWeightedProgressions



namespace GoldbachWeightedProgressions
noncomputable section

def pairSum (N d : ℕ) (X Y k l : ℝ) (s t : ℂ) : ℂ :=
  ∑ m ∈ window X, ∑ n ∈ window Y,
    if (m*n).Coprime N ∧ d ∣ m+n then coefficient X k s m * coefficient Y l t n else 0

private theorem opposite_sum (d m n : ℕ) [NeZero d] (hn : n.Coprime d) :
    (∑ χ : DirichletCharacter ℂ d, χ (-1 : ZMod d) * χ (m : ZMod d) * (χ⁻¹) (n : ZMod d)) =
      if d ∣ m+n then (d.totient : ℂ) else 0 := by
  have hnUnit := (ZMod.isUnit_iff_coprime n d).mpr hn
  have hrinv : Ring.inverse (n : ZMod d) = (n : ZMod d)⁻¹ := by
    rcases hnUnit with ⟨u, hu⟩
    rw [← hu, Ring.inverse_unit, ZMod.inv_coe_unit]
  have hχ (χ : DirichletCharacter ℂ d) :
      χ (-1 : ZMod d) * χ (m : ZMod d) * (χ⁻¹) (n : ZMod d) =
        χ ((n : ZMod d)⁻¹) * χ (-(m : ZMod d)) := by
    rw [MulChar.inv_apply, hrinv, ← map_mul, neg_one_mul, mul_comm]
  simp_rw [hχ]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hnUnit (-(m : ZMod d))]
  simp only [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff, add_comm n m]

theorem pair_projection (N d : ℕ) [NeZero d] (hd : d ∣ N) (X Y k l : ℝ) (s t : ℂ) :
    (∑ χ : DirichletCharacter ℂ d, χ (-1 : ZMod d) *
      restrictedWindow N d X k s χ * restrictedWindow N d Y l t (χ⁻¹)) =
      (d.totient : ℂ) * pairSum N d X Y k l s t := by
  classical
  let A (χ : DirichletCharacter ℂ d) (m : ℕ) :=
    if m.Coprime N then coefficient X k s m * χ (m : ZMod d) else 0
  let B (χ : DirichletCharacter ℂ d) (n : ℕ) :=
    if n.Coprime N then coefficient Y l t n * (χ⁻¹) (n : ZMod d) else 0
  change (∑ χ : DirichletCharacter ℂ d, χ (-1 : ZMod d) * (∑ m ∈ window X, A χ m) *
    (∑ n ∈ window Y, B χ n)) = (d.totient : ℂ) * pairSum N d X Y k l s t
  have hx (χ : DirichletCharacter ℂ d) :
      χ (-1 : ZMod d) * (∑ m ∈ window X, A χ m) * (∑ n ∈ window Y, B χ n) =
        ∑ m ∈ window X, ∑ n ∈ window Y, (χ (-1 : ZMod d) * A χ m) * B χ n := by
    calc
      _ = (∑ m ∈ window X, χ (-1 : ZMod d) * A χ m) * (∑ n ∈ window Y, B χ n) := by
        congr 1
        rw [Finset.mul_sum]
      _ = _ := by rw [Finset.sum_mul]; simp only [Finset.mul_sum]
  simp_rw [hx]
  unfold pairSum
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  change (∑ χ : DirichletCharacter ℂ d, χ (-1 : ZMod d) * A χ m * B χ n) =
    (d.totient : ℂ) * (if (m*n).Coprime N ∧ d ∣ m+n then
      coefficient X k s m * coefficient Y l t n else 0)
  by_cases hm : m.Coprime N <;> by_cases hn : n.Coprime N
  · have hcop : (m*n).Coprime N := Nat.coprime_mul_iff_left.mpr ⟨hm, hn⟩
    calc
      _ = ∑ χ : DirichletCharacter ℂ d, (coefficient X k s m * coefficient Y l t n) *
          (χ (-1 : ZMod d) * χ (m : ZMod d) * (χ⁻¹) (n : ZMod d)) := by
        apply Finset.sum_congr rfl
        intro χ _
        have hA : A χ m = coefficient X k s m * χ (m : ZMod d) := ite_eq_left hm
        have hB : B χ n = coefficient Y l t n * (χ⁻¹) (n : ZMod d) := ite_eq_left hn
        rw [hA, hB]
        ring
      _ = _ := by
        rw [← Finset.mul_sum, opposite_sum d m n (hn.coprime_dvd_right hd)]
        by_cases h : d ∣ m+n <;> simp [h, hcop, mul_comm]
  all_goals simp [A, B, hm, hn, Nat.coprime_mul_iff_left]

private theorem opposite_one (d : ℕ) : (1 : DirichletCharacter ℂ d) (-1 : ZMod d) = 1 := by
  exact MulChar.one_apply isUnit_one.neg

theorem character_product_error (d : ℕ) [NeZero d] (A B : DirichletCharacter ℂ d → ℂ)
    (u v : ℂ) (e f : ℝ) (he : 0 ≤ e) (_hf : 0 ≤ f)
    (hA : ∀ χ, ‖A χ - (if χ = 1 then u else 0)‖ ≤ e)
    (hB : ∀ χ, ‖B χ - (if χ = 1 then v else 0)‖ ≤ f) :
    ‖(∑ χ : DirichletCharacter ℂ d, χ (-1 : ZMod d) * A χ * B χ) - u*v‖ ≤
      (‖u‖*f + ‖v‖*e) + (d.totient : ℝ)*(e*f) := by
  classical
  let err : ℝ := ‖u‖*f + ‖v‖*e
  have hmain : (∑ χ : DirichletCharacter ℂ d, if χ = 1 then u*v else 0) = u*v := by simp
  have hlinear : ‖A 1 * B 1 - u*v‖ ≤ err + e*f := by
    have h₁ : ‖A 1 - u‖ ≤ e := by simpa using hA 1
    have h₂ : ‖B 1 - v‖ ≤ f := by simpa using hB 1
    rw [show A 1 * B 1 - u*v = u*(B 1-v) + v*(A 1-u) + (A 1-u)*(B 1-v) by ring]
    calc
      _ ≤ ‖u*(B 1-v)‖ + ‖v*(A 1-u)‖ + ‖(A 1-u)*(B 1-v)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := by
        simp only [norm_mul, err]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
          (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))) (mul_le_mul h₁ h₂ (norm_nonneg _) he)
  have hpoint (χ : DirichletCharacter ℂ d) :
      ‖χ (-1 : ZMod d) * A χ * B χ - (if χ = 1 then u*v else 0)‖ ≤
        (if χ = 1 then err else 0) + e*f := by
    by_cases hc : χ = 1
    · simpa [hc, opposite_one] using hlinear
    have h₁ : ‖A χ‖ ≤ e := by simpa [hc] using hA χ
    have h₂ : ‖B χ‖ ≤ f := by simpa [hc] using hB χ
    simp only [hc, ite_false, sub_zero, zero_add, norm_mul]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)) (norm_nonneg _)).trans
      (mul_le_mul h₁ h₂ (norm_nonneg _) he)
  rw [← hmain, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun χ _ => hpoint χ)).trans_eq ?_)
  have hcard : Fintype.card (DirichletCharacter ℂ d) = d.totient := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d]
  simp [Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul, err]

end
end GoldbachWeightedProgressions


open GoldbachWeightedProgressions

theorem Conjectures.Goldbach.AlpogeRoutePostGrhWeightedProgressionPairs : (by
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
  dsimp only
  intro N d hd hN hdN C hC hψ X Y k l hX hY hk hk' hl hl' s t hs ht
  have hcoef (Z b : ℝ) (z : ℂ) (n : ℕ) :
      (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (b : ℂ)*(n : ℂ)/(Z : ℂ)) *
        ((n : ℂ)/(Z : ℂ))^(-z) = coefficient Z b z n := by
    unfold coefficient weight
    push_cast
    rw [mul_div_assoc]
    ring
  simp_rw [hcoef]
  change ‖pairSum N d X Y k l s t - mainTerm X k s * mainTerm Y l t / (d.totient : ℂ)‖ ≤
    (‖mainTerm X k s‖ * windowError C N d Y t + ‖mainTerm Y l t‖ * windowError C N d X s) /
      (d.totient : ℝ) + windowError C N d X s * windowError C N d Y t
  have hE (Z : ℝ) (hz : 1 ≤ Z) (z : ℂ) : 0 ≤ windowError C N d Z z := by
    have hlog : 0 ≤ Real.log (2 * Z) := Real.log_nonneg (by linarith)
    unfold windowError
    positivity
  have hA := character_window N d hN C hC X k s hX hk hk' hs hψ
  have hB (χ : DirichletCharacter ℂ d) := character_window N d hN C hC Y l t hY hl hl' ht hψ (χ⁻¹)
  have herr := character_product_error d (restrictedWindow N d X k s)
    (fun χ => restrictedWindow N d Y l t (χ⁻¹)) (mainTerm X k s) (mainTerm Y l t)
    (windowError C N d X s) (windowError C N d Y t) (hE X hX s) (hE Y hY t) hA
    (fun χ => by simpa only [inv_eq_one] using hB χ)
  simp only [pair_projection N d hdN X Y k l s t] at herr
  have hφ : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hφC : (d.totient : ℂ) ≠ 0 := by exact_mod_cast hφ.ne'
  have hbalance : pairSum N d X Y k l s t - mainTerm X k s * mainTerm Y l t / (d.totient : ℂ) =
      ((d.totient : ℂ) * pairSum N d X Y k l s t - mainTerm X k s * mainTerm Y l t) / (d.totient : ℂ) := by
    field_simp [hφC]
  rw [hbalance, norm_div, Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right herr hφ.le).trans_eq ?_
  rw [add_div, mul_comm (d.totient : ℝ), mul_div_cancel_right₀ _ hφ.ne']
