import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticArcCover
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.Library.VinogradovMeanValue

section
namespace KawadaWooley.QuarticWeight
open Finset AnalyticNumberTheory.ExponentialSums
noncomputable section

theorem prime_fourth_step {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    w4 (p^(e+4)) = w4 (p^e)/(p:ℝ) := by
  let u := (e-1)/4
  let v := (e-1) % 4+1
  have hv1 : 1 ≤ v := by dsimp [v]; omega
  have hv4 : v ≤ 4 := by dsimp [v]; omega
  have heq : e = 4*u+v := by dsimp [u,v]; omega
  have heq' : e+4 = 4*(u+1)+v := by omega
  rw [heq',w4_prime_power hp _ _ hv1 hv4,heq,w4_prime_power hp _ _ hv1 hv4]
  have hpR : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hstep (x : ℝ) : (p:ℝ)^(-((u+1:ℕ):ℝ)-x) = (p:ℝ)^(-(u:ℝ)-x)/(p:ℝ) := by
    rw [show -((u+1:ℕ):ℝ)-x = (-(u:ℝ)-x)-1 by push_cast; ring,Real.rpow_sub hpR,Real.rpow_one]
  split_ifs <;> rw [hstep]
  ring

private theorem complete_trivial (q a : ℕ) : ‖completeExpSum q a 4‖ ≤ (q:ℝ) := by
  unfold completeExpSum
  apply (norm_sum_le _ _).trans_eq
  have hi (x : ℕ) : ((x:ℂ)^4).im = 0 := by
    rw [show (x:ℂ)^4 = ((x:ℝ)^4:ℝ) by push_cast; rfl,Complex.ofReal_im]
  simp [Complex.norm_exp,hi]

private theorem bad_factor_small {e a : ℕ} (he : e ≤ 5) :
    ‖completeExpSum (2^e) a 4‖ ≤ 32*((2^e:ℕ):ℝ)*w4 (2^e) := by
  let q := 2^e
  have hq : 0 < q := pow_pos (by norm_num) _
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hq0 := zero_lt_one.trans_le hq1
  have h32 : (q:ℝ) ≤ 32 := by exact_mod_cast (show q ≤ 2^5 from Nat.pow_le_pow_right (by norm_num) he)
  have hh : (1:ℝ)/(q:ℝ) ≤ w4 q := by
    calc
      _ = (q:ℝ)^(-(1:ℝ)) := by rw [Real.rpow_neg hq0.le,Real.rpow_one,one_div]
      _ ≤ (q:ℝ)^(-(1/2):ℝ) := Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
      _ ≤ _ := (w4_bounds hq).1
  have hw := (div_le_iff₀ hq0).mp hh
  apply (complete_trivial _ _).trans
  change (q:ℝ) ≤ 32*(q:ℝ)*w4 q
  nlinarith only [h32,mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ)≤32)]

private theorem odd_prime_base {p e a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpa : ¬ p ∣ a) (he : 1 ≤ e) (he4 : e ≤ 4) :
    ‖completeExpSum (p^e) a 4‖ ≤ ((p^e:ℕ):ℝ)*w4 (p^e) := by
  have hpk : ¬p ∣ 4 := by
    intro h
    have hd : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2^2 from h)
    exact hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp hd).symm
  have hweight := w4_prime_power hp 0 e he he4
  simp only [Nat.mul_zero,Nat.zero_add,Nat.cast_zero,neg_zero,zero_sub] at hweight
  rw [hweight,Nat.cast_pow]
  have hpR : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  by_cases h : e = 1
  · subst e
    simp only [pow_one,ite_true]
    apply (completeExpSum_prime_bound hp hpa (by decide : 1 ≤ 4)).trans_eq
    rw [Real.sqrt_eq_rpow,show (1/2:ℝ) = 1+ -(1/2) by norm_num,Real.rpow_add hpR,Real.rpow_one]
    norm_num
    ring
  · rw [ite_eq_right h,completeExpSum_prime_pow_intermediate hp hpa hpk (by omega) he4,
      norm_pow,Complex.norm_natCast,Real.rpow_neg hpR.le,Real.rpow_one]
    apply le_of_eq
    have : e = (e-1)+1 := by omega
    nth_rw 2 [this]
    rw [pow_succ]
    field_simp

private theorem prime_power_complete {p : ℕ} (hp : p.Prime) (a : ℕ) (hpa : ¬p ∣ a) :
    ∀ e : ℕ, 1 ≤ e → ‖completeExpSum (p^e) a 4‖ ≤
      (if p=2 then (32:ℝ) else 1) * ((p^e:ℕ):ℝ) * w4 (p^e) := by
  intro e
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    intro he
    by_cases hsmall : p = 2 ∧ e ≤ 5
    · rcases hsmall with ⟨rfl,hs⟩
      simpa only [ite_true] using bad_factor_small (a := a) hs
    by_cases he4 : e ≤ 4
    · have hp2 : p ≠ 2 := fun h => hsmall ⟨h,by omega⟩
      simpa only [ite_eq_right hp2,one_mul] using odd_prime_base hp hp2 hpa he he4
    have hred : completeExpSum (p^e) a 4 = (p:ℂ)^3 * completeExpSum (p^(e-4)) a 4 := by
      by_cases h : p = 2
      · subst p
        exact completeExpSum_prime_pow_reduction hp hpa (by decide) (τ := 2)
          (by decide) (by decide) (by omega) (by omega)
      · have hpk : ¬p ∣ 4 := by
          intro hd
          apply h
          exact ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow (show p ∣ 2^2 from hd))).symm
        exact completeExpSum_prime_pow_reduction hp hpa (by decide) (τ := 0)
          (by simp) (by simpa using hpk) (by omega) (by omega)
    have hpR : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    rw [hred,norm_mul,norm_pow,Complex.norm_natCast]
    apply (mul_le_mul_of_nonneg_left (ih (e-4) (by omega) (by omega)) (by positivity : 0 ≤ (p:ℝ)^3)).trans_eq
    have h4 : e-4+4=e := by omega
    have hpowe : (p:ℝ)^e = (p:ℝ)^(e-4)*(p:ℝ)^4 :=
      (congrArg (fun k : ℕ => (p:ℝ)^k) h4.symm).trans (pow_add _ _ _)
    have hw : w4 (p^e) = w4 (p^(e-4))/(p:ℝ) :=
      (congrArg (fun k : ℕ => w4 (p^k)) h4.symm).trans (prime_fourth_step hp (by omega))
    simp only [Nat.cast_pow,hpowe,hw]
    field_simp

private def badFactor (q : ℕ) : ℝ := if 2 ∣ q then 32 else 1

private theorem badFactor_mul {x y : ℕ} (h : x.Coprime y) :
    badFactor (x*y) = badFactor x * badFactor y := by
  have hn : ¬(2 ∣ x ∧ 2 ∣ y) := by
    rintro ⟨hx,hy⟩
    have hd := Nat.dvd_gcd hx hy
    rw [h.gcd_eq_one] at hd
    norm_num at hd
  unfold badFactor
  by_cases hx : 2 ∣ x <;> by_cases hy : 2 ∣ y
  · exact (hn ⟨hx,hy⟩).elim
  all_goals simp [Nat.prime_two.dvd_mul,hx,hy]

/-- The normalized complete quartic Weyl sum satisfies (2.3) for every modulus. -/
theorem complete_sum_bound (q a : ℕ) (hq : 0 < q) (hcop : a.Coprime q) :
    ‖completeExpSum q a 4‖ ≤ 32*(q:ℝ)*w4 q := by
  have hall : ∀ q : ℕ, ∀ a : ℕ, 0 < q → a.Coprime q →
      ‖completeExpSum q a 4‖ ≤ badFactor q*(q:ℝ)*w4 q := by
    apply Nat.recOnPosPrimePosCoprime
    · intro p e hp he a hq hc
      have hpa : ¬ p ∣ a := by
        have hh := hc.coprime_dvd_right (dvd_pow_self p he.ne')
        exact hp.coprime_iff_not_dvd.mp hh.symm
      have h2 : 2 ∣ p^e ↔ p=2 := by
        constructor
        · intro h
          exact (hp.dvd_iff_eq (by decide : 2 ≠ 1)).mp (Nat.prime_two.dvd_of_dvd_pow h)
        · rintro rfl
          exact dvd_pow_self 2 he.ne'
      simpa only [badFactor,h2] using prime_power_complete hp a hpa e he
    · simp
    · intro a _ _
      simp [badFactor,completeExpSum]
    · intro x y _ _ h hx hy a hq hc
      have hx' := hx (a*y^3) (Nat.pos_of_mul_pos_right hq)
        ((hc.coprime_dvd_right (dvd_mul_right x y)).mul_left (h.symm.pow_left 3))
      have hy' := hy (a*x^3) (Nat.pos_of_mul_pos_left hq)
        ((hc.coprime_dvd_right (dvd_mul_left y x)).mul_left (h.pow_left 3))
      rw [completeExpSum_mul_coprime h a (by decide : 1 ≤ 4),norm_mul,
        Nat.cast_mul,w4_coprime h,badFactor_mul h]
      apply (mul_le_mul hx' hy' (norm_nonneg _) ((norm_nonneg _).trans hx')).trans_eq
      ring
  apply (hall q a hq hcop).trans
  have h32 : badFactor q ≤ 32 := by unfold badFactor; split_ifs <;> norm_num
  gcongr
  exact w4_nonneg q

end
end KawadaWooley.QuarticWeight
end

section
namespace KawadaWooley.QuarticMonomial
open KawadaWooley.QuarticWeight
noncomputable section

/-- On the complement of a quartic rational arc, the complete-sum weight saves one eighth. -/
theorem minor_weight_scaled {P t ρ : ℝ} (hr : 0 < ρ) {q : ℕ} (hP : 0 < P) (hq : 0 < q) (ht : 0 ≤ t)
    (hout : ρ*P^(1/2:ℝ) ≤ (q:ℝ)*(1+t)) :
    w4 q*P/(1+t) ≤ (4^256*ρ^(-(1/4):ℝ))*P^(7/8:ℝ) := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hu : 0 < 1+t := by linarith
  have hu1 : 1 ≤ 1+t := by linarith
  have hd : (1+t)⁻¹ ≤ (1+t)^(-(1/4):ℝ) := by
    rw [←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
  have hw := (w4_bounds hq).2
  have hm := Real.rpow_le_rpow_of_nonpos (mul_pos hr (Real.rpow_pos_of_pos hP _)) hout (show (-(1/4):ℝ) ≤ 0 by norm_num)
  rw [Real.mul_rpow hq'.le hu.le,Real.mul_rpow hr.le (Real.rpow_nonneg hP.le _),←Real.rpow_mul hP.le] at hm
  calc
    _ = P*(w4 q*(1+t)⁻¹) := by ring
    _ ≤ P*((4^256*(q:ℝ)^(-(1/4):ℝ))*(1+t)^(-(1/4):ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hw hd (by positivity) (by positivity)) hP.le
    _ = (4^256*P)*((q:ℝ)^(-(1/4):ℝ)*(1+t)^(-(1/4):ℝ)) := by ring
    _ ≤ (4^256*P)*(ρ^(-(1/4):ℝ)*P^((1/2:ℝ)*(-(1/4)))) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = (4^256*ρ^(-(1/4):ℝ))*(P^(1:ℝ)*P^((1/2:ℝ)*(-(1/4)))) := by rw [Real.rpow_one]; ring
    _ = _ := by rw [←Real.rpow_add hP]; norm_num

/-- On the complement of a quartic rational arc, the complete-sum weight saves one eighth. -/
theorem minor_weight {P t : ℝ} {q : ℕ} (hP : 0 < P) (hq : 0 < q) (ht : 0 ≤ t)
    (hout : P^(1/2:ℝ) ≤ (q:ℝ)*(1+t)) :
    w4 q*P/(1+t) ≤ 4^256*P^(7/8:ℝ) := by
  simpa only [one_mul,Real.one_rpow,mul_one] using (minor_weight_scaled (ρ := 1) (by norm_num) hP hq ht (by simpa only [one_mul] using hout))

end
end KawadaWooley.QuarticMonomial
end

section
namespace KawadaWooley.QuarticWeight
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

/-- The summand occurring in (2.4). -/
def weightMoment (η ξ : ℝ) (q : ℕ) : ℝ := (q:ℝ)^η * w4 q ^ ξ

theorem prime_power_moment_geometric (η ξ : ℝ) (hη : 0 ≤ η) (hξ : 0 < ξ)
    {β : ℝ} (hβ : 1 ≤ β) (hβ₁ : β ≤ ξ/2-η) (hβ₂ : β ≤ ξ-4*η)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    weightMoment η ξ (p^(k+1)) ≤ 2*4^ξ*(p:ℝ)^(-β)*((2:ℝ)^(-(1/4):ℝ))^k := by
  let u := k/4
  let v := k % 4 + 1
  have hv1 : 1 ≤ v := by dsimp [v]; omega
  have hv4 : v ≤ 4 := by dsimp [v]; omega
  have he : k+1 = 4*u+v := by dsimp [u,v]; omega
  have hpr : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hu : 0 ≤ (u:ℝ) := Nat.cast_nonneg _
  let t := if v=1 then (1/2:ℝ) else 1
  let c := if v=1 then (4:ℝ) else 1
  have ht : (v:ℝ)*η-t*ξ ≤ -β := by
    by_cases h : v=1
    · simp only [t,h,ite_true,Nat.cast_one,one_mul]; linarith
    · simp only [t,h,ite_false,one_mul]
      have hv : (v:ℝ) ≤ 4 := by exact_mod_cast hv4
      linarith only [hβ₂,mul_le_mul_of_nonneg_right hv hη]
  have hc : 0 ≤ c := by dsimp [c]; split_ifs <;> norm_num
  have hc4 : c^ξ ≤ (4:ℝ)^ξ := by
    apply Real.rpow_le_rpow hc _ hξ.le
    dsimp [c]; split_ifs <;> norm_num
  have he' : ((4*u+v:ℕ):ℝ) = 4*(u:ℝ)+v := by push_cast; rfl
  have hw : w4 (p^(4*u+v)) = c*(p:ℝ)^(-(u:ℝ)-t) := by
    rw [w4_prime_power hp u v hv1 hv4]
    dsimp [c,t]; split_ifs <;> simp
  have hge : (4*η-ξ)*(u:ℝ) ≤ -(u:ℝ) := by
    nlinarith only [mul_le_mul_of_nonneg_right (show 4*η-ξ ≤ -1 by linarith) hu]
  have hmain : weightMoment η ξ (p^(k+1)) ≤ (4:ℝ)^ξ*(p:ℝ)^(-β)*(p:ℝ)^(-(u:ℝ)) := by
    rw [weightMoment,he,hw,Nat.cast_pow,← Real.rpow_natCast_mul hpr.le,
      Real.mul_rpow hc (Real.rpow_nonneg hpr.le _),← Real.rpow_mul hpr.le,he']
    calc
      _ = c^ξ*(p:ℝ)^(((4*(u:ℝ)+v)*η)+(-(u:ℝ)-t)*ξ) := by rw [Real.rpow_add hpr]; ring
      _ ≤ 4^ξ*(p:ℝ)^((-β)+(-(u:ℝ))) := by
        apply mul_le_mul hc4 _ (Real.rpow_nonneg hpr.le _) (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hp1 (by nlinarith only [ht,hge])
      _ = _ := by rw [Real.rpow_add hpr]; ring
  have hgeom : (p:ℝ)^(-(u:ℝ)) ≤ 2*((2:ℝ)^(-(1/4):ℝ))^k := by
    apply (Real.rpow_le_rpow_of_nonpos (by norm_num) h2 (neg_nonpos.mpr hu)).trans
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    have hR : (k:ℝ)+1=4*(u:ℝ)+(v:ℝ) := by exact_mod_cast he
    have hv : (v:ℝ) ≤ 4 := by exact_mod_cast hv4
    calc
      _ ≤ (2:ℝ)^(1+ (-(1/4):ℝ)*k) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := by rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]
  exact hmain.trans ((mul_le_mul_of_nonneg_left hgeom (by positivity : 0 ≤ (4:ℝ)^ξ*(p:ℝ)^(-β))).trans_eq (by ring))

/-- Strict range of (2.4), including the cubic power of w₄ needed by (5.10). -/
theorem weight_moment_summable {η ξ : ℝ} (hη : 0 ≤ η) (h₁ : 2*η+2 < ξ) (h₂ : 4*η+1 < ξ) :
    Summable (weightMoment η ξ) := by
  let β := min (ξ/2-η) (ξ-4*η)
  have hβ : 1 < β := lt_min (by linarith) (by linarith)
  have hξ : 0 < ξ := by linarith
  apply summable_of_prime_power_bound (C := 2*(4:ℝ)^ξ) (β := β) (r := (2:ℝ)^(-(1/4):ℝ))
  · simp [weightMoment,w4,Real.zero_rpow hξ.ne']
  · simp [weightMoment]
  · intro q; exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (w4_nonneg _) _)
  · intro x y h
    rw [weightMoment,weightMoment,weightMoment,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      w4_coprime h,Real.mul_rpow (w4_nonneg _) (w4_nonneg _)]
    ring
  · positivity
  · exact hβ
  · positivity
  · exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  · exact fun hp k => prime_power_moment_geometric η ξ hη hξ hβ.le (min_le_left ..) (min_le_right ..) hp k

end
end KawadaWooley.QuarticWeight
end
