import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.PrimePowerGauss
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.Library.VinogradovMeanValue

section
namespace KawadaWooley.QuinticWeight
open Finset AnalyticNumberTheory.ExponentialSums
noncomputable section

theorem prime_fifth_step {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    w5 (p^(e+5)) = w5 (p^e)/(p:ℝ) := by
  let u := (e-1)/5
  let v := (e-1) % 5+1
  have hv1 : 1 ≤ v := by dsimp [v]; omega
  have hv5 : v ≤ 5 := by dsimp [v]; omega
  have heq : e = 5*u+v := by dsimp [u,v]; omega
  have heq' : e+5 = 5*(u+1)+v := by omega
  rw [heq',w5_prime_power hp _ _ hv1 hv5,heq,w5_prime_power hp _ _ hv1 hv5]
  have hpR : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hstep (x : ℝ) : (p:ℝ)^(-((u+1:ℕ):ℝ)-x) = (p:ℝ)^(-(u:ℝ)-x)/(p:ℝ) := by
    rw [show -((u+1:ℕ):ℝ)-x = (-(u:ℝ)-x)-1 by push_cast; ring,Real.rpow_sub hpR,Real.rpow_one]
  split_ifs <;> rw [hstep]
  ring

private theorem complete_trivial (q a : ℕ) : ‖completeExpSum q a 5‖ ≤ (q:ℝ) := by
  unfold completeExpSum
  apply (norm_sum_le _ _).trans_eq
  have hi (x : ℕ) : ((x:ℂ)^5).im = 0 := by
    rw [show (x:ℂ)^5 = ((x:ℝ)^5:ℝ) by push_cast; rfl,Complex.ofReal_im]
  simp [Complex.norm_exp,hi]


private theorem bad_factor_small {e a : ℕ} (he : 1≤e) (hs : e ≤ 5) :
    ‖completeExpSum (5^e) a 5‖ ≤ 5*((5^e:ℕ):ℝ)*w5 (5^e) := by
  have hbase := w5_prime_power (by decide : Nat.Prime 5) 0 e he hs
  simp only [Nat.mul_zero,Nat.zero_add,Nat.cast_zero,neg_zero,zero_sub,Nat.cast_ofNat] at hbase
  have hlow : (1/5:ℝ) ≤ w5 (5^e) := by
    rw [hbase]
    by_cases h : e=1
    · rw [ite_eq_left h]
      have h1 : (1/5:ℝ) ≤ (5:ℝ)^(-(1/2):ℝ) := by
        rw [show (1/5:ℝ) = (5:ℝ)^(-(1:ℝ)) by norm_num]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      linarith
    · rw [ite_eq_right h]
      norm_num
  apply (complete_trivial _ _).trans
  nlinarith only [mul_le_mul_of_nonneg_left hlow (show 0 ≤ ((5^e:ℕ):ℝ) by positivity)]

private theorem good_prime_base {p e a : ℕ} (hp : p.Prime) (hp5 : p ≠ 5)
    (hpa : ¬ p ∣ a) (he : 1 ≤ e) (he5 : e ≤ 5) :
    ‖completeExpSum (p^e) a 5‖ ≤ ((p^e:ℕ):ℝ)*w5 (p^e) := by
  have hpk : ¬p ∣ 5 := fun h => hp5 (((by decide : Nat.Prime 5).dvd_iff_eq hp.ne_one).mp h).symm
  have hweight := w5_prime_power hp 0 e he he5
  simp only [Nat.mul_zero,Nat.zero_add,Nat.cast_zero,neg_zero,zero_sub] at hweight
  rw [hweight,Nat.cast_pow]
  have hpR : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  by_cases h : e = 1
  · subst e
    simp only [pow_one,ite_true]
    apply (completeExpSum_prime_bound hp hpa (by decide : 1 ≤ 5)).trans_eq
    rw [Real.sqrt_eq_rpow,show (1/2:ℝ) = 1+ -(1/2) by norm_num,Real.rpow_add hpR,Real.rpow_one]
    norm_num
    ring
  · rw [ite_eq_right h,completeExpSum_prime_pow_intermediate hp hpa hpk (by omega) he5,
      norm_pow,Complex.norm_natCast,Real.rpow_neg hpR.le,Real.rpow_one]
    apply le_of_eq
    have : e = (e-1)+1 := by omega
    nth_rw 2 [this]
    rw [pow_succ]
    field_simp

private theorem prime_power_complete {p : ℕ} (hp : p.Prime) (a : ℕ) (hpa : ¬p ∣ a) :
    ∀ e : ℕ, 1 ≤ e → ‖completeExpSum (p^e) a 5‖ ≤
      (if p=5 then (5:ℝ) else 1) * ((p^e:ℕ):ℝ) * w5 (p^e) := by
  intro e
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    intro he
    by_cases hsmall : p = 5 ∧ e ≤ 5
    · rcases hsmall with ⟨rfl,hs⟩
      simpa only [ite_true] using bad_factor_small (a := a) he hs
    by_cases he5 : e ≤ 5
    · have hp5 : p ≠ 5 := fun h => hsmall ⟨h,by omega⟩
      simpa only [ite_eq_right hp5,one_mul] using good_prime_base hp hp5 hpa he he5
    have hred : completeExpSum (p^e) a 5 = (p:ℂ)^4 * completeExpSum (p^(e-5)) a 5 := by
      by_cases h : p = 5
      · subst p
        exact completeExpSum_prime_pow_reduction hp hpa (by decide) (τ := 1)
          (by decide) (by decide) (by omega) (by omega)
      · have hpk : ¬p ∣ 5 := fun hd => h (((by decide : Nat.Prime 5).dvd_iff_eq hp.ne_one).mp hd).symm
        exact completeExpSum_prime_pow_reduction hp hpa (by decide) (τ := 0)
          (by simp) (by simpa using hpk) (by omega) (by omega)
    have hpR : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    rw [hred,norm_mul,norm_pow,Complex.norm_natCast]
    apply (mul_le_mul_of_nonneg_left (ih (e-5) (by omega) (by omega)) (by positivity : 0 ≤ (p:ℝ)^4)).trans_eq
    have h5 : e-5+5=e := by omega
    have hpowe : (p:ℝ)^e = (p:ℝ)^(e-5)*(p:ℝ)^5 :=
      (congrArg (fun k : ℕ => (p:ℝ)^k) h5.symm).trans (pow_add _ _ _)
    have hw : w5 (p^e) = w5 (p^(e-5))/(p:ℝ) :=
      (congrArg (fun k : ℕ => w5 (p^k)) h5.symm).trans (prime_fifth_step hp (by omega))
    simp only [Nat.cast_pow,hpowe,hw]
    field_simp

private def badFactor (q : ℕ) : ℝ := if 5 ∣ q then 5 else 1

private theorem badFactor_mul {x y : ℕ} (h : x.Coprime y) :
    badFactor (x*y) = badFactor x * badFactor y := by
  have hn : ¬(5 ∣ x ∧ 5 ∣ y) := by
    rintro ⟨hx,hy⟩
    have hd := Nat.dvd_gcd hx hy
    rw [h.gcd_eq_one] at hd
    norm_num at hd
  unfold badFactor
  by_cases hx : 5 ∣ x <;> by_cases hy : 5 ∣ y
  · exact (hn ⟨hx,hy⟩).elim
  all_goals simp [(by decide : Nat.Prime 5).dvd_mul,hx,hy]

/-- The normalized complete quintic Weyl sum satisfies (2.3) for every modulus. -/
theorem complete_sum_bound (q a : ℕ) (hq : 0 < q) (hcop : a.Coprime q) :
    ‖completeExpSum q a 5‖ ≤ 5*(q:ℝ)*w5 q := by
  have hall : ∀ q : ℕ, ∀ a : ℕ, 0 < q → a.Coprime q →
      ‖completeExpSum q a 5‖ ≤ badFactor q*(q:ℝ)*w5 q := by
    apply Nat.recOnPosPrimePosCoprime
    · intro p e hp he a hq hc
      have hpa : ¬ p ∣ a := by
        have hh := hc.coprime_dvd_right (dvd_pow_self p he.ne')
        exact hp.coprime_iff_not_dvd.mp hh.symm
      have h5 : 5 ∣ p^e ↔ p=5 := by
        constructor
        · intro h
          exact (hp.dvd_iff_eq (by decide : 5 ≠ 1)).mp ((by decide : Nat.Prime 5).dvd_of_dvd_pow h)
        · rintro rfl
          exact dvd_pow_self 5 he.ne'
      simpa only [badFactor,h5] using prime_power_complete hp a hpa e he
    · simp
    · intro a _ _
      simp [badFactor,completeExpSum]
    · intro x y _ _ h hx hy a hq hc
      have hx' := hx (a*y^4) (Nat.pos_of_mul_pos_right hq)
        ((hc.coprime_dvd_right (dvd_mul_right x y)).mul_left (h.symm.pow_left 4))
      have hy' := hy (a*x^4) (Nat.pos_of_mul_pos_left hq)
        ((hc.coprime_dvd_right (dvd_mul_left y x)).mul_left (h.pow_left 4))
      rw [completeExpSum_mul_coprime h a (by decide : 1 ≤ 5),norm_mul,
        Nat.cast_mul,w5_coprime h,badFactor_mul h]
      apply (mul_le_mul hx' hy' (norm_nonneg _) ((norm_nonneg _).trans hx')).trans_eq
      ring
  apply (hall q a hq hcop).trans
  have h5 : badFactor q ≤ 5 := by unfold badFactor; split_ifs <;> norm_num
  gcongr
  exact w5_nonneg q

end
end KawadaWooley.QuinticWeight
end

section
namespace KawadaWooley.QuinticPruning
open QuinticWeight
noncomputable section

/-- Decay of Kawada and Wooley’s weight in the combined height of a rational arc. -/
theorem height_decay {L u η ν : ℝ} {q : ℕ} (hL : 0 < L) (hu : 0 ≤ u) (hq : 0 < q)
    (hν : 0 ≤ ν) (hν1 : ν ≤ 1) (hη : η+ν ≤ 1/5) (hheight : L ≤ (q:ℝ)*(1+u)) :
    (q:ℝ)^η*w5 q/(1+u) ≤ 5^3125*L^(-ν) := by
  have hq0 : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from hq)
  have hu1 : 1 ≤ 1+u := by linarith
  have hv := Real.rpow_le_rpow_of_nonpos hL hheight (neg_nonpos.mpr hν)
  rw [Real.mul_rpow hq0.le (zero_le_one.trans hu1)] at hv
  have hqr : (q:ℝ)^η*w5 q ≤ 5^3125*(q:ℝ)^(-ν) := by
    calc _ ≤ (q:ℝ)^η*(5^3125*(q:ℝ)^(-(1/5):ℝ)) :=
               mul_le_mul_of_nonneg_left (w5_upper q) (Real.rpow_nonneg hq0.le _)
         _ = 5^3125*(q:ℝ)^(η+(-(1/5):ℝ)) := by rw [Real.rpow_add hq0]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)) (by positivity)
  have hinv : (1+u)⁻¹ ≤ (1+u)^(-ν) := by
    rw [←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
  rw [div_eq_mul_inv]
  calc _ ≤ (5^3125*(q:ℝ)^(-ν))*(1+u)^(-ν) := mul_le_mul hqr hinv (by positivity) (by positivity)
       _ = 5^3125*((q:ℝ)^(-ν)*(1+u)^(-ν)) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left hv (by positivity)


end
end KawadaWooley.QuinticPruning
end

section
namespace KawadaWooley.QuinticWeight
open Finset Filter
noncomputable section

private theorem summable_of_prime_power_bound (f : ℕ → ℝ) (hf₀ : f 0 = 0) (hf₁ : f 1 = 1)
    (hf : ∀ n, 0 ≤ f n) (hm : ∀ {x y : ℕ}, x.Coprime y → f (x*y) = f x*f y)
    {C β r : ℝ} (hC : 0 ≤ C) (hβ : 1 < β) (hr0 : 0 ≤ r) (hr : r < 1)
    (hb : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, f (p^(k+1)) ≤ C*(p:ℝ)^(-β)*r^k) :
    Summable f := by
  classical
  have hg := summable_geometric_of_lt_one hr0 hr
  let D := C*(1-r)⁻¹
  have hD : 0 ≤ D := mul_nonneg hC (inv_nonneg.mpr (by linarith))
  have htail {p : ℕ} (hp : p.Prime) : Summable (fun k : ℕ => f (p^(k+1))) :=
    (hg.mul_left (C*(p:ℝ)^(-β))).of_nonneg_of_le (fun k => hf _) (hb hp)
  have hlocal {p : ℕ} (hp : p.Prime) : Summable (fun k : ℕ => ‖f (p^k)‖) := by
    simp only [Real.norm_of_nonneg (hf _)]
    exact (summable_nat_add_iff 1).mp (htail hp)
  have hsum {p : ℕ} (hp : p.Prime) : (∑' e : ℕ, f (p^e)) ≤ 1+D*(p:ℝ)^(-β) := by
    have hs : Summable (fun k : ℕ => f (p^k)) := (summable_nat_add_iff 1).mp (htail hp)
    rw [hs.tsum_eq_zero_add,pow_zero,hf₁]
    apply add_le_add_right
    apply ((htail hp).tsum_le_tsum (hb hp) (hg.mul_left (C*(p:ℝ)^(-β)))).trans_eq
    rw [tsum_mul_left,tsum_geometric_of_lt_one hr0 hr]
    ring
  have hbigs : Summable (fun p : ℕ => D*(p:ℝ)^(-β)) :=
    (Real.summable_nat_rpow.mpr (by linarith : -β < -1)).mul_left D
  apply summable_of_sum_range_le (c := Real.exp (∑' p : ℕ, D*(p:ℝ)^(-β))) hf
  intro N
  obtain ⟨hs,he⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum hf₁ hm
    (fun hp => hlocal hp) N
  have hind := hasSum_subtype_iff_indicator.mp he
  have h0 : ∀ n : ℕ, 0 ≤ (N.smoothNumbers.indicator f) n := Set.indicator_nonneg fun n _ => hf n
  calc
    _ = ∑ n ∈ range N, (N.smoothNumbers.indicator f) n := by
      refine sum_congr rfl fun n hn => ?_
      obtain rfl | hpos := Nat.eq_zero_or_pos n
      · simp [hf₀,Set.indicator_apply]
      · rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt hpos (mem_range.mp hn))]
    _ ≤ ∏ p ∈ N.primesBelow, ∑' k : ℕ, f (p^k) :=
      (hind.summable.sum_le_tsum _ (fun n _ => h0 n)).trans_eq hind.tsum_eq
    _ ≤ ∏ p ∈ N.primesBelow, Real.exp (D*(p:ℝ)^(-β)) := by
      apply prod_le_prod₀ (fun p _ => tsum_nonneg fun k => hf _)
      intro p hp
      exact (hsum (Nat.prime_of_mem_primesBelow hp)).trans
        ((by linarith only [Real.add_one_le_exp (D*(p:ℝ)^(-β))]))
    _ = Real.exp (∑ p ∈ N.primesBelow, D*(p:ℝ)^(-β)) := (Real.exp_sum ..).symm
    _ ≤ _ := Real.exp_le_exp.mpr (hbigs.sum_le_tsum _ (fun p _ => mul_nonneg hD (Real.rpow_nonneg (Nat.cast_nonneg _) _)))

/-- The summand occurring in (2.5). -/
def weightMoment (η ξ : ℝ) (q : ℕ) : ℝ := (q:ℝ)^η * w5 q ^ ξ

theorem prime_power_moment_geometric (η ξ : ℝ) (hη : 0 ≤ η) (hξ : 0 < ξ)
    {β : ℝ} (hβ : 1 ≤ β) (hβ₁ : β ≤ ξ/2-η) (hβ₂ : β ≤ ξ-5*η)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    weightMoment η ξ (p^(k+1)) ≤ 2*5^ξ*(p:ℝ)^(-β)*((2:ℝ)^(-(1/5):ℝ))^k := by
  let u := k/5
  let v := k % 5+1
  have hv1 : 1 ≤ v := by dsimp [v]; omega
  have hv5 : v ≤ 5 := by dsimp [v]; omega
  have he : k+1 = 5*u+v := by dsimp [u,v]; omega
  have hpr : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hu : 0 ≤ (u:ℝ) := Nat.cast_nonneg _
  let t := if v=1 then (1/2:ℝ) else 1
  let c := if v=1 then (5:ℝ) else 1
  have ht : (v:ℝ)*η-t*ξ ≤ -β := by
    by_cases h : v=1
    · simp only [t,h,ite_true,Nat.cast_one,one_mul]; linarith
    · simp only [t,h,ite_false,one_mul]
      have hv : (v:ℝ) ≤ 5 := by exact_mod_cast hv5
      linarith only [hβ₂,mul_le_mul_of_nonneg_right hv hη]
  have hc : 0 ≤ c := by dsimp [c]; split_ifs <;> norm_num
  have hc5 : c^ξ ≤ (5:ℝ)^ξ := by
    apply Real.rpow_le_rpow hc _ hξ.le
    dsimp [c]; split_ifs <;> norm_num
  have he' : ((5*u+v:ℕ):ℝ) = 5*(u:ℝ)+v := by push_cast; rfl
  have hw : w5 (p^(5*u+v)) = c*(p:ℝ)^(-(u:ℝ)-t) := by
    rw [w5_prime_power hp u v hv1 hv5]
    dsimp [c,t]; split_ifs <;> simp
  have hge : (5*η-ξ)*(u:ℝ) ≤ -(u:ℝ) := by
    nlinarith only [mul_le_mul_of_nonneg_right (show 5*η-ξ ≤ -1 by linarith) hu]
  have hmain : weightMoment η ξ (p^(k+1)) ≤ (5:ℝ)^ξ*(p:ℝ)^(-β)*(p:ℝ)^(-(u:ℝ)) := by
    rw [weightMoment,he,hw,Nat.cast_pow,← Real.rpow_natCast_mul hpr.le,
      Real.mul_rpow hc (Real.rpow_nonneg hpr.le _),← Real.rpow_mul hpr.le,he']
    calc
      _ = c^ξ*(p:ℝ)^(((5*(u:ℝ)+v)*η)+(-(u:ℝ)-t)*ξ) := by rw [Real.rpow_add hpr]; ring
      _ ≤ 5^ξ*(p:ℝ)^((-β)+(-(u:ℝ))) := by
        apply mul_le_mul hc5 _ (Real.rpow_nonneg hpr.le _) (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hp1 (by nlinarith only [ht,hge])
      _ = _ := by rw [Real.rpow_add hpr]; ring
  have hgeom : (p:ℝ)^(-(u:ℝ)) ≤ 2*((2:ℝ)^(-(1/5):ℝ))^k := by
    apply (Real.rpow_le_rpow_of_nonpos (by norm_num) h2 (neg_nonpos.mpr hu)).trans
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    have hR : (k:ℝ)+1=5*(u:ℝ)+(v:ℝ) := by exact_mod_cast he
    have hv : (v:ℝ) ≤ 5 := by exact_mod_cast hv5
    calc
      _ ≤ (2:ℝ)^(1+ (-(1/5):ℝ)*k) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := by rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]
  exact hmain.trans ((mul_le_mul_of_nonneg_left hgeom (by positivity : 0 ≤ (5:ℝ)^ξ*(p:ℝ)^(-β))).trans_eq (by ring))

/-- Strict range of (2.5), including the cubic power of w₅ needed by (6.34). -/
theorem weight_moment_summable {η ξ : ℝ} (hη : 0 ≤ η) (h₁ : 2*η+2 < ξ) (h₂ : 5*η+1 < ξ) :
    Summable (weightMoment η ξ) := by
  let β := min (ξ/2-η) (ξ-5*η)
  have hβ : 1 < β := lt_min (by linarith) (by linarith)
  have hξ : 0 < ξ := by linarith
  apply summable_of_prime_power_bound (C := 2*(5:ℝ)^ξ) (β := β) (r := (2:ℝ)^(-(1/5):ℝ))
  · simp [weightMoment,w5,Real.zero_rpow hξ.ne']
  · simp [weightMoment]
  · intro q; exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (w5_nonneg _) _)
  · intro x y h
    rw [weightMoment,weightMoment,weightMoment,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      w5_coprime h,Real.mul_rpow (w5_nonneg _) (w5_nonneg _)]
    ring
  · positivity
  · exact hβ
  · positivity
  · exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  · exact fun hp k => prime_power_moment_geometric η ξ hη hξ hβ.le (min_le_left ..) (min_le_right ..) hp k

end
end KawadaWooley.QuinticWeight
end
