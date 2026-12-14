import Mathlib
import Main
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh

-- Uses the registered Schoenfeld and Montgomery–Vaughan bounds and the verified GRH package.

open MeasureTheory Set
namespace Wide

-- The theta estimate follows the published RhTheta proof from the two verified bounds.
private theorem rh_theta_bound (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    (x : ℝ) (hx : (73.2 : ℝ) ≤ x) :
    |(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - x| ≤
      Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) +
        Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x := by
  have hψ := Conjectures.Goldbach.RhSchoenfeldPsi hRH x hx
  have hθ := Conjectures.Goldbach.ExplicitPsiSubTheta x (by linarith)
  have hdiff : |(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ)) -
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n)| ≤
      Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x := by
    rw [abs_of_nonpos]
    · linarith [hθ.2]
    · linarith [hθ.1]
  have htri := abs_sub_le
    ((∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ)))
    ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n)) x
  linarith


theorem thetaErrorBudget (t : ℝ) (ht : 100000000 ≤ t) :
    Real.sqrt t * Real.log t ^ 2 / (8 * Real.pi) + Real.log 4 * Real.sqrt t +
      2 * t ^ (1 / 3 : ℝ) * Real.log t ≤ t / 400 := by
  let v := (t / 100000000) ^ (1 / 4 : ℝ)
  have hv : 1 ≤ v := Real.one_le_rpow (by linarith : 1 ≤ t / 100000000) (by norm_num)
  have ht0 : 0 < t := by linarith
  have hv4 : v ^ 4 = t / 100000000 := by
    dsimp [v]; rw [← Real.rpow_mul_natCast (by positivity)]; norm_num
  have hst : Real.sqrt t = 10000 * v ^ 2 := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg t) (by positivity)).mp
    rw [Real.sq_sqrt ht0.le]
    nlinarith only [hv4]
  have hlog10 : Real.log (10 : ℝ) ≤ 5/2 := by
    have h : (10 : ℝ)^2 ≤ Real.exp 5 := by
      rw [show (5:ℝ) = (5:ℕ)*(1:ℝ) by norm_num, Real.exp_nat_mul]
      have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
        (show (2.7:ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 5
      norm_num at hpow ⊢; linarith
    have hlog := Real.log_le_log (by norm_num : 0 < (10:ℝ)^2) h
    rw [Real.log_pow, Real.log_exp] at hlog; norm_num at hlog; linarith
  have hlogt : Real.log t ≤ 20*v := by
    have he : t = (10:ℝ)^8 * v^4 := by nlinarith [hv4]
    rw [he, Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
    norm_num; linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < v)]
  have hcub : t^(1/3:ℝ) ≤ 500*v^2 := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
    rw [← Real.rpow_mul_natCast ht0.le]; norm_num
    have h1 : 1 ≤ v^2 := one_le_pow₀ hv
    nlinarith [mul_nonneg (show 0 ≤ v^4 by positivity) (sub_nonneg.mpr h1), hv4]
  have h4 : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
  have hl0 := Real.log_nonneg (by linarith : 1 ≤ t)
  have hs := pow_le_pow_left₀ hl0 hlogt 2
  have hfrac : Real.sqrt t * Real.log t ^ 2 / (8*Real.pi) ≤
      (10000*v^2)*(20*v)^2/24 := by
    rw [hst]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hs (by positivity))
      (by norm_num) (by linarith [Real.pi_gt_three])
  have hterm := mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg t)
  have hterm' := mul_le_mul (show 2*t^(1/3:ℝ) ≤ 2*(500*v^2) by linarith) hlogt hl0 (by positivity)
  have hv2 : v^2 ≤ v^4 := pow_le_pow_right₀ hv (by decide)
  have hv3 : v^3 ≤ v^4 := pow_le_pow_right₀ hv (by decide)
  calc
    _ ≤ (10000*v^2)*(20*v)^2/24 + 2*Real.sqrt t + 2*(500*v^2)*(20*v) :=
      by linarith only [hfrac, hterm, hterm']
    _ ≤ _ := by rw [hst]; nlinarith only [hv2, hv3, hv4, sq_nonneg (v^2)]


private noncomputable def wt (n : ℕ) : ℝ := if n.Prime then Real.log n else 0
private noncomputable def theta (t : ℝ) : ℝ := ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, wt n

private theorem of_theta (hθ : ∀ t : ℝ, 100000000 ≤ t → |theta t-t| ≤ t/400)
    (X : ℝ) (hX : 2000000000 ≤ X) :
    (∑ r ∈ ((Finset.Ioc ⌊X/20⌋₊ ⌊X⌋₊).filter Nat.Prime), Real.log (r:ℝ)*((r:ℝ)/X)^(13/16:ℝ))
      ≤ ((2/400:ℝ)+(399/400:ℝ)*(16/29:ℝ))*X := by
  let a := X/20
  let s : ℝ := 13/16
  let f : ℝ → ℝ := fun t => t ^ s
  have hXa : 0 < X := by linarith
  have ha : 100000000 ≤ a := by dsimp [a]; linarith
  have hapos : 0 < a := by linarith
  have hab : a ≤ X := by dsimp [a]; linarith
  have hs : 0 < s := by norm_num [s]
  have df : deriv f = fun t => s*t^(s-1) := Real.deriv_rpow_const' s
  have hint : IntegrableOn (deriv f) (Set.Icc a X) := by
    rw [df]; apply ContinuousOn.integrableOn_Icc
    exact continuousOn_const.mul (continuousOn_id.rpow_const (fun t ht => Or.inl (by change t ≠ 0; linarith [ht.1])))
  have he := sum_mul_eq_sub_sub_integral_mul wt hapos.le hab
    (f := f) (fun t ht => (Real.hasDerivAt_rpow_const (p:=s) (Or.inl (by linarith [ht.1] : t ≠ 0))).differentiableAt) hint
  change (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊X⌋₊, f k * wt k) = f X * theta X - f a * theta a -
    ∫ t in Set.Ioc a X, deriv f t * theta t at he
  have h0 : IntegrableOn (fun t : ℝ => (399/400)*s*t^s) (Set.Ioc a X) := by
    apply IntegrableOn.mono_set _ Set.Ioc_subset_Icc_self
    exact (continuousOn_const.mul (Real.continuous_rpow_const hs.le).continuousOn).integrableOn_Icc
  have h1 : IntegrableOn (fun t : ℝ => deriv f t * theta t) (Set.Ioc a X) :=
    (integrableOn_mul_sum_Icc wt hapos.le (m:=0) hint).mono_set Set.Ioc_subset_Icc_self
  have hlow := setIntegral_mono_on h0 h1 measurableSet_Ioc (fun t ht => by
    have ht' : 0 < t := hapos.trans ht.1
    have hθt := (abs_le.mp (hθ t (ha.trans ht.1.le))).1
    rw [df]; dsimp only
    have htone : t^(s-1)*t = t^s := by
      rw [← Real.rpow_add_one ht'.ne']; congr 1; ring
    rw [← htone]
    calc _ = (s*t^(s-1))*(399/400*t) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have heval : (∫ t in Set.Ioc a X, (399/400:ℝ)*s*t^s) =
      (399/400)*s*((X^(s+1)-a^(s+1))/(s+1)) := by
    rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
  rw [heval] at hlow
  have hXθ := (abs_le.mp (hθ X (by linarith))).2
  have haθ := (abs_le.mp (hθ a ha)).1
  have htX := mul_le_mul_of_nonneg_left (show theta X ≤ (401/400)*X by linarith) (Real.rpow_nonneg hXa.le s)
  have hta := mul_le_mul_of_nonneg_left (show 399/400*a ≤ theta a by linarith) (Real.rpow_nonneg hapos.le s)
  rw [Real.rpow_add_one hXa.ne', Real.rpow_add_one hapos.ne'] at hlow
  have hsum : (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊X⌋₊, f k * wt k) ≤
      ((2/400:ℝ)+(399/400:ℝ)*(16/29:ℝ))*X*X^s := by
    dsimp only [f] at he
    have hnon := mul_nonneg (Real.rpow_nonneg hapos.le s) hapos.le
    norm_num [s] at hlow htX hta hnon he ⊢
    linarith
  have hXpow := Real.rpow_pos_of_pos hXa s
  have hrewrite : (∑ r ∈ ((Finset.Ioc ⌊X/20⌋₊ ⌊X⌋₊).filter Nat.Prime), Real.log (r:ℝ)*((r:ℝ)/X)^s) =
      (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊X⌋₊, f k * wt k) / X^s := by
    rw [Finset.sum_filter, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k hk; by_cases hp : k.Prime
    · simp only [hp, ite_true, wt, f, Real.div_rpow (Nat.cast_nonneg k) hXa.le]; ring
    · simp [hp,wt]
  change (∑ r ∈ ((Finset.Ioc ⌊X/20⌋₊ ⌊X⌋₊).filter Nat.Prime), Real.log (r:ℝ)*((r:ℝ)/X)^s) ≤ _
  rw [hrewrite]; exact (div_le_iff₀ hXpow).2 hsum

private theorem of_error (budget : ∀ (t : ℝ), 100000000 ≤ t →
    Real.sqrt t * Real.log t ^ 2 / (8 * Real.pi) + Real.log 4 * Real.sqrt t +
      2 * t ^ (1 / 3 : ℝ) * Real.log t ≤ t / 400)
    (X : ℝ) (hX : 2000000000 ≤ X) :
    (∑ r ∈ ((Finset.Ioc ⌊X/20⌋₊ ⌊X⌋₊).filter Nat.Prime), Real.log (r:ℝ)*((r:ℝ)/X)^(13/16:ℝ))
      ≤ ((2/400:ℝ)+(399/400:ℝ)*(16/29:ℝ))*X := by
  apply of_theta _ X hX
  intro t ht
  have hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
    intro s hs hs1
    simpa only [DirichletCharacter.LFunction_modOne_eq] using
      LFunction_ne_zero_of_half_lt_re 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr hs1)
  have h := (rh_theta_bound hRH t (by linarith)).trans (budget t ht)
  have equal : theta t = ∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ) := by
    have sets : ((Finset.Icc 0 ⌊t⌋₊).filter Nat.Prime) = ((Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨_, hk⟩, hp⟩
        exact ⟨⟨hp.one_lt.le,hk⟩,hp⟩
      · rintro ⟨⟨_,hk⟩,hp⟩
        exact ⟨⟨Nat.zero_le _,hk⟩,hp⟩
    rw [← sets, Finset.sum_filter]; rfl
  rwa [equal]

theorem weighted (X : ℝ) (hX : 2000000000 ≤ X) :
    (∑ r ∈ ((Finset.Ioc ⌊X/20⌋₊ ⌊X⌋₊).filter Nat.Prime),
      Real.log (r:ℝ)*((r:ℝ)/X)^(13/16:ℝ)) ≤ ((2/400:ℝ)+(399/400:ℝ)*(16/29:ℝ))*X :=
  of_error thetaErrorBudget X hX

end Wide

namespace Wide

private theorem power_ratio_log (X r A : ℝ) (hX : 0 < X) (hr : 0 < r)
    (hrX : r ≤ X) (ha : 0 < A) (hAr : A ≤ Real.log r) :
    Real.log X ≤ Real.log r * (X/r)^(1/A) := by
  have hratio : 1 ≤ X/r := (one_le_div hr).mpr hrX
  have hlog := Real.log_nonneg hratio
  have hprod : Real.log r * (Real.log (X/r) / A) ≥ Real.log (X/r) := by
    rw [mul_div_assoc', ge_iff_le, le_div_iff₀ ha]
    exact mul_le_mul_of_nonneg_left hAr hlog |>.trans_eq (mul_comm _ _)
  have he := Real.add_one_le_exp (Real.log (X/r) / A)
  rw [Real.rpow_def_of_pos (div_pos hX hr)]
  rw [show Real.log (X/r) * (1/A) = Real.log (X/r)/A by ring]
  have hid := Real.log_div hX.ne' hr.ne'
  nlinarith [mul_le_mul_of_nonneg_left he (ha.le.trans hAr)]

theorem logWeight (X r : ℝ) (hX : 2000000000 ≤ X) (hl : X/20 < r) (hr : r ≤ X) :
    2*(r/20000)/Real.log (r/20000) ≤
      ((3*X)/(16000*(Real.log X)^2)) * (Real.log r * (r/X)^(13/16:ℝ)) := by
  have hxp : 0 < X := by linarith
  have hrp : 0 < r := by linarith
  have hlr : 16 ≤ Real.log r := by
    have hh : (2:ℝ)^24 ≤ r := by norm_num1; linarith
    have h := Real.log_le_log (by positivity) hh
    rw [Real.log_pow] at h
    norm_num1 at h
    linarith [Real.log_two_gt_d9]
  have hld : 8 ≤ Real.log (r/20000) := by
    have hh : (2:ℝ)^12 ≤ r/20000 := by norm_num1; linarith
    have h := Real.log_le_log (by positivity) hh
    rw [Real.log_pow] at h
    norm_num1 at h
    linarith [Real.log_two_gt_d9]
  have hxlog : 0 < Real.log X := Real.log_pos (by linarith)
  have hadd : Real.log X ≤ (15/8:ℝ)*Real.log (X/20000) := by
    have hh : (20000:ℝ)^15 ≤ X^7 := by
      calc
        _ ≤ (2000000000:ℝ)^7 := by norm_num
        _ ≤ _ := by gcongr
    have h := Real.log_le_log (by positivity) hh
    rw [Real.log_pow, Real.log_pow] at h
    rw [Real.log_div hxp.ne' (by norm_num)]
    norm_num at h
    linarith
  have h1 := power_ratio_log X r 16 hxp hrp hr (by norm_num) hlr
  have h2 := power_ratio_log (X/20000) (r/20000) 8 (by positivity) (by positivity)
    (by linarith) (by norm_num) hld
  have hrat : X / 20000 / (r / 20000) = X / r := by ring
  rw [hrat] at h2
  have h3 : (Real.log X)^2 ≤ (15/8:ℝ) * Real.log r * Real.log (r/20000) *
      (X/r)^(3/16:ℝ) := by
    have h2' : Real.log X ≤ (15/8:ℝ)*(Real.log (r/20000)*(X/r)^(1/8:ℝ)) :=
      hadd.trans (by gcongr)
    have h := mul_le_mul h1 h2' hxlog.le (by positivity)
    rw [sq]
    refine h.trans_eq ?_
    have hh : (X/r)^(3/16:ℝ) = (X/r)^(1/16:ℝ) * (X/r)^(1/8:ℝ) := by
      rw [← Real.rpow_add (div_pos hxp hrp)]
      norm_num
    rw [hh]
    ring
  have h4 : X * (r/X)^(13/16:ℝ) = r * (X/r)^(3/16:ℝ) := by
    have he : (13/16:ℝ) = 1 + -(3/16) := by norm_num
    rw [he, Real.rpow_add (div_pos hrp hxp), Real.rpow_one, Real.rpow_neg (by positivity : 0 ≤ r/X),
      ← Real.inv_rpow (by positivity : 0 ≤ r / X)]
    rw [inv_div]
    field_simp
  have hrlog : 0 < Real.log (r/20000) := by linarith
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hrlog (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h3 hrp.le,
    (congrArg (fun t : ℝ => t * Real.log r * Real.log (r/20000)) h4 : X*(r/X)^(13/16:ℝ)*Real.log r*Real.log (r/20000) = r*(X/r)^(3/16:ℝ)*Real.log r*Real.log (r/20000))]

end Wide

namespace Wide

private noncomputable def primes (x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime

private noncomputable def window (x y : ℝ) : Finset ℕ := primes (x+y) \ primes x

private theorem prime_count (x : ℝ) :
    AnalyticNumberTheory.PrimeDistribution.piAP x 1 0 = ((primes x).card : ℝ) := by
  simp [AnalyticNumberTheory.PrimeDistribution.piAP,
    AnalyticNumberTheory.PrimeDistribution.primeCountingAP,primes,Nat.ModEq,Nat.mod_one]

private theorem mem_primes {p : ℕ} {x : ℝ} (hp : p.Prime) :
    p ∈ primes x ↔ (p:ℝ) ≤ x := by
  simp only [primes,Finset.mem_filter,Finset.mem_Icc,hp,and_true,
    hp.one_le, true_and]
  exact Nat.le_floor_iff' hp.ne_zero

private theorem window_bound (x y : ℝ) (hx : 0 ≤ x) (hy : 1 < y) :
    ((window x y).card:ℝ) ≤ 2*y / Real.log y := by
  have sub : primes x ⊆ primes (x+y) := by
    intro p hp
    have pp := (Finset.mem_filter.mp hp).2
    exact (mem_primes pp).2 (by linarith [(mem_primes pp).1 hp])
  have h := AnalyticNumberTheory.SieveMethods.brun_titchmarsh_two
    (x:=x) (y:=y) (q:=1) (a:=0) hx (by decide) (by simpa using hy)
  rw [prime_count,prime_count] at h
  rw [window,Finset.card_sdiff_of_subset sub,Nat.cast_sub (Finset.card_le_card sub)]
  simpa using h

end Wide

theorem Conjectures.Goldbach.AlpogeLiuChenWideWindowUpperBandJointSieve : (by
  classical
  exact
    ∀ N : ℕ, 4*10^18 ≤ N → Even N →
      let sources := (Finset.Ico 2 N).filter fun p =>
        p.Prime ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ p+r*q = N ∧
          Real.sqrt (N : ℝ)/20 < (r : ℝ) ∧ 20000*q ≤ 20001*r
      (sources.card : ℝ) ≤ 21*(N : ℝ)/(50000*(Real.log (N : ℝ))^2)) := by
  classical
  intro N hN _
  let X := Real.sqrt (N : ℝ)
  have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hsq : X ^ 2 = (N : ℝ) := Real.sq_sqrt hN0
  have hX : 2000000000 ≤ X := (Real.le_sqrt (by norm_num) hN0).mpr
    (by exact_mod_cast hN)
  have hXpos : 0 < X := by linarith
  let P := (Finset.Ioc ⌊X / 20⌋₊ ⌊X⌋₊).filter Nat.Prime
  let W (r : ℕ) := Wide.window (r : ℝ) ((r : ℝ) / 20000)
  let E := (Finset.Ico 2 N).filter fun p => p.Prime ∧ ∃ r q : ℕ,
    r.Prime ∧ q.Prime ∧ r < q ∧ p + r*q = N ∧ X/20 < (r : ℝ) ∧ 20000*q ≤ 20001*r
  change (E.card : ℝ) ≤ _
  have hR {r : ℕ} (hr : r ∈ P) : X/20 < (r : ℝ) ∧ (r : ℝ) ≤ X := by
    have h := Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1
    exact ⟨Nat.lt_of_floor_lt h.1, (Nat.le_floor_iff hXpos.le).mp h.2⟩
  have hsub : E ⊆ P.biUnion (fun r => (W r).image (fun q => N-r*q)) := by
    intro p hp
    obtain ⟨_,r,q,hr,hq,hrq,hNsum,hrLow,hratio⟩ := (Finset.mem_filter.mp hp).2
    have hrSq : r^2 ≤ N := calc
      _ = r*r := pow_two r
      _ ≤ r*q := Nat.mul_le_mul_left _ hrq.le
      _ ≤ N := by omega
    have hrHigh : (r : ℝ) ≤ X := (Real.le_sqrt (by positivity) hN0).mpr
      (by exact_mod_cast hrSq)
    apply Finset.mem_biUnion.mpr
    refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨(Nat.floor_lt (by positivity : 0 ≤ X / 20)).mpr hrLow, Nat.le_floor hrHigh⟩, hr⟩,
      Finset.mem_image.mpr ⟨q, ?_, by omega⟩⟩
    apply Finset.mem_sdiff.mpr
    refine ⟨(Wide.mem_primes hq).mpr ?_, fun h => ?_⟩
    · have hrq' : 20000 * (q : ℝ) ≤ 20001 * (r : ℝ) := by exact_mod_cast hratio
      linarith
    · have hn := (Wide.mem_primes hq).mp h
      exact (not_lt_of_ge hn) (by exact_mod_cast hrq)
  have hcard : E.card ≤ ∑ r ∈ P, (W r).card :=
    (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum (fun r _ => Finset.card_image_le)))
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  let K : ℝ := 3*X / (16000*(Real.log X)^2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  calc
    _ ≤ ∑ r ∈ P, ((W r).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ r ∈ P, K * (Real.log (r : ℝ) * ((r : ℝ)/X)^(13/16 : ℝ)) := by
      apply Finset.sum_le_sum
      intro r hr
      have ⟨hlo, hhi⟩ := hR hr
      have hy : 1 < (r : ℝ)/20000 := by linarith
      exact (Wide.window_bound _ _ (Nat.cast_nonneg r) hy).trans
        (Wide.logWeight X r hX hlo hhi)
    _ = K * ∑ r ∈ P, Real.log (r : ℝ) * ((r : ℝ)/X)^(13/16 : ℝ) :=
      (Finset.mul_sum ..).symm
    _ ≤ K * (((2/400 : ℝ)+(399/400 : ℝ)*(16/29 : ℝ))*X) :=
      mul_le_mul_of_nonneg_left (Wide.weighted X hX) hK
    _ ≤ _ := by
      rw [← hsq, Real.log_pow]
      dsimp only [K]
      field_simp
      norm_num
