import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriOneBase
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriPComplete
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriPrimeGcd
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriFiber
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriBumpMass

/- TriZeroTau -/
section

/-! The divisor estimate below adapts the proof of the authors of
Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.TauBound
to the present smaller loss scale. -/

open Finset Filter
namespace Tri

/- The split at small primes follows the idea of
AlpogeAquilaCutoffGap.card_divisors_le_const_rpow in
Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanCutoffGap.Helpers.
Working with a fixed integral power of the divisor count suffices here. -/
private theorem tau_power (k : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ^ k ≤ B * n := by
  obtain ⟨C, hC⟩ := (tendsto_pow_const_div_const_pow_of_one_lt k
    (show (1 : ℝ) < 2 by norm_num)).bddAbove_range
  let A := max 1 (2 * C)
  have hA : 1 ≤ A := le_max_left _ _
  have hterm (p e : ℕ) (hp : 2 ≤ p) :
      (((e + 1 : ℕ) : ℝ) ^ k) ≤ (if p < 2 ^ k then A else 1) * (p : ℝ) ^ e := by
    split
    · have hv : (((e + 1 : ℕ) : ℝ) ^ k) / 2 ^ (e + 1) ≤ C :=
        hC (Set.mem_range_self (e + 1))
      calc
        _ ≤ C * 2 ^ (e + 1) := (div_le_iff₀ (by positivity)).mp hv
        _ = (2 * C) * 2 ^ e := by rw [pow_succ]; ring
        _ ≤ _ := mul_le_mul (le_max_right _ _)
          (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp) e)
          (by positivity) (zero_le_one.trans hA)
    · next h =>
      rw [one_mul]
      have he : e + 1 ≤ 2 ^ e := Nat.lt_two_pow_self
      have hpow := Nat.pow_le_pow_left he k
      rw [pow_right_comm] at hpow
      exact_mod_cast (hpow.trans (Nat.pow_le_pow_left (le_of_not_gt h) e))
  refine ⟨A ^ (2 ^ k : ℕ), one_le_pow₀ hA, ?_⟩
  intro n hn
  have hfac : (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) = n := by
    have h := Nat.prod_factorization_pow_eq_self hn.ne'
    rw [Finsupp.prod, Nat.support_factorization] at h
    exact_mod_cast h
  rw [Nat.card_divisors hn.ne', Nat.cast_prod, ← Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p < 2 ^ k then A else 1) * (p : ℝ) ^ n.factorization p :=
      prod_le_prod₀ (fun _ _ => by positivity)
        (fun p hp => hterm p _ (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib, hfac, ← Finset.prod_filter, prod_const]
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg n)
      apply pow_le_pow_right₀ hA
      exact (card_le_card (t := range (2 ^ k)) (fun _ hp =>
        mem_range.mpr (mem_filter.mp hp).2)).trans_eq (card_range _)

theorem tau_eventually_aux (k : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ m : ℕ, 0 < m → (m : ℝ) ≤ X ^ k → (m.divisors.card : ℝ) ≤ X := by
  obtain ⟨B, hB, hb⟩ := tau_power (k + 1)
  filter_upwards [eventually_ge_atTop B] with X hX
  intro m hm hmx
  have hx := zero_le_one.trans (hB.trans hX)
  apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero k) hx
  exact (hb m hm).trans ((mul_le_mul hX hmx (Nat.cast_nonneg m) hx).trans_eq
    (pow_succ' X k).symm)

private theorem l_million (x n : ℕ) : L x ^ (1000000 * n) = (x:ℝ)^n := by
  rw [l_pow, Nat.cast_mul, show 0.000001 * (((1000000:ℕ):ℝ) * n) = (n:ℝ) by
    norm_num
    ring, Real.rpow_natCast]

theorem tau_ten : ∀ᶠ x : ℕ in atTop, ∀ c : ℕ, 0 < c →
    (c:ℝ) ≤ (x:ℝ)^10 → (c.divisors.card:ℝ) ≤ L x := by
  have ht : Tendsto L atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.000001)).comp
      tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (tau_eventually_aux (1000000 * 10))] with x hx
  intro c hc hu
  apply hx c hc
  rwa [l_million]

end Tri

end

/- TriPrime -/
section

/-! Nonzero Fourier frequencies when the common factor is a prime.
The condition p ≤ F and the two powers of p from the size and the
number of fibres combine to give three savings at exponent 0.0676. -/

namespace Tri
open Filter Finset Real
noncomputable section

variable {x D Q U E p t j : ℕ}

private theorem prime_scale (h : Cluster x D Q U E p t j) (hp : p ≠ 1) :
    L x ^ 406 * (F Q U * D * B x D Q U ^ 2) ≤
      (p : ℝ)^2 * Real.sqrt ((U:ℝ)*D) := by
  obtain ⟨he, _, hp0⟩ := h.kind.resolve_left (fun he => hp he.1)
  have hd := h.toScale.d_pos
  have hu := h.toScale.u_pos
  have hq := h.toScale.q_pos
  have hx := h.toScale.x_pos
  have hf := h.toScale.f_pos
  have hb := h.toScale.b_pos
  have hp' : 0 < (p:ℝ) := by exact_mod_cast h.hp
  have hpF : (p:ℝ) ≤ F Q U := by
    have hz := h.size
    rw [he, Nat.cast_one, one_mul] at hz
    have hj : (1:ℝ) ≤ j := by exact_mod_cast h.hj
    exact le_trans (le_mul_of_one_le_right hp'.le hj) hz
  have hD := log_le_log hd h.dhi
  have hU := log_le_log hu h.uhi
  have hP := log_le_log (rpow_pos_of_pos hx _) hp0
  have hF := log_le_log hp' hpF
  rw [log_rpow hx] at hD hU hP
  have hL : 0 < L x := Real.rpow_pos_of_pos hx _
  have huD := mul_pos hu hd
  have logB : log (B x D Q U) = log Q + 2*log D - (log x - log U) := by
    rw [B, log_div (by positivity) h.toScale.m_pos.ne',
      log_mul hq.ne' (by positivity), log_pow, M, log_div hx.ne' hu.ne']
    norm_num
  have logF : log (F Q U) = log U - log Q := log_div hu.ne' hq.ne'
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [l_pow x 406, log_mul (Real.rpow_pos_of_pos hx _).ne' (by positivity),
    log_mul (mul_pos hf hd).ne' (by positivity), log_mul hf.ne' hd.ne',
    log_mul (pow_pos hp' 2).ne' (by positivity), log_sqrt huD.le, log_mul hu.ne' hd.ne',
    log_pow, log_pow, log_rpow hx]
  push_cast
  linarith only [logB, logF, hD, hU, hP, hF, log_natCast_nonneg x]

private theorem prime_modulus (h : Scale x D Q U)
    {v : ℕ} (htu : t ∈ sset x D) (hv : p*v < 2*U) :
    ((p*(v*t) : ℕ):ℝ) ≤ (x:ℝ)^10 := by
  have hx : (2:ℝ) ≤ x := by exact_mod_cast h.hx
  have hx1 : (1:ℝ) ≤ x := by linarith
  have hD : (D:ℝ) ≤ x := h.dhi.trans (Real.rpow_le_self_of_one_le hx1 (by norm_num))
  have hU : (U:ℝ) ≤ x := h.uhi.trans (Real.rpow_le_self_of_one_le hx1 (by norm_num))
  have ht : (t:ℝ) ≤ 2*D := by exact_mod_cast (mem_Ico.mp (mem_filter.mp htu).1).2.le
  have hv' : (p:ℝ)*v ≤ 2*U := by exact_mod_cast hv.le
  rw [← mul_assoc, Nat.cast_mul, Nat.cast_mul]
  calc
    _ ≤ (2*(x:ℝ)) * (2*x) := by
      apply mul_le_mul (hv'.trans (by gcongr)) (ht.trans (by gcongr)) <;> positivity
    _ ≤ ((x:ℝ)*x) * (x*x) := by gcongr
    _ = (x:ℝ)^4 := by ring
    _ ≤ _ := pow_le_pow_right₀ hx1 (by decide)

private theorem prime_vcard (hp : p ≠ 1) (hp' : 0 < p) :
    ((vs U p t j).card : ℝ) ≤ 2 * (U:ℝ) / p := by
  have hs : vs U p t j ⊆ Icc 1 (2*U/p) := by
    intro v hv
    obtain ⟨hv, h⟩ := mem_filter.mp hv
    refine mem_Icc.mpr ⟨(mem_Icc.mp hv).1, (Nat.le_div_iff_mul_le hp').mpr ?_⟩
    rw [mul_comm]
    exact (h.resolve_left hp).2.1.le
  have hc : (vs U p t j).card ≤ 2*U/p := by
    simpa using card_le_card hs
  exact (le_div_iff₀ (Nat.cast_pos.mpr hp')).mpr (by
    exact_mod_cast (Nat.le_div_iff_mul_le hp').mp hc)

private theorem prime_acard {s s' : ℕ} {A : Finset (ℤ × ℤ)}
    (ha : fiberOK x D Q U s s' A) (h : Scale x D Q U) :
    (A.card : ℝ) ≤ (2 * (L x * B x D Q U))^2 := by
  have hs : A ⊆ modes x D Q U ×ˢ modes x D Q U := fun z hz =>
    mem_product.mpr ⟨(ha z hz).1,(ha z hz).2.1⟩
  have hc : (modes x D Q U).card = 2 * ⌊L x * B x D Q U⌋₊ := by
    simpa only [modes, sum_const, smul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel] using
      (sum_freq_abs ⌊L x * B x D Q U⌋₊ (fun _ => 1))
  have hl : 0 < L x := Real.rpow_pos_of_pos h.x_pos _
  have hb := h.b_pos
  have ha' := Nat.cast_le (α := ℝ) |>.mpr (card_le_card hs)
  rw [card_product, hc, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, ← sq] at ha'
  apply ha'.trans
  gcongr
  exact Nat.floor_le (by positivity)


private theorem prime_pay {c : ℕ} {T : ℝ} (hT : 0 < T) (hc : T ≤ (c:ℝ))
    {W Z : ℂ} (hw : ‖W‖ ≤ 2) {m : ℤ}
    (hz : ‖Z‖ ≤ (c.divisors.card:ℝ) * Real.sqrt c * Real.sqrt (c.gcd m.natAbs)) :
    ‖W * Z / (c:ℂ)‖ ≤ (2 * (c.divisors.card:ℝ) / Real.sqrt T) *
      Real.sqrt (c.gcd m.natAbs) := by
  have hc' := hT.trans_le hc
  have hs := Real.sqrt_le_sqrt hc
  rw [norm_div, norm_mul, Complex.norm_natCast, div_mul_eq_mul_div]
  refine (div_le_div_iff₀ hc' (Real.sqrt_pos_of_pos hT)).mpr ?_
  calc
    _ ≤ 2 * ((c.divisors.card:ℝ) * Real.sqrt c * Real.sqrt (c.gcd m.natAbs)) *
        Real.sqrt c := by gcongr
    _ = 2 * (c.divisors.card:ℝ) * Real.sqrt (c.gcd m.natAbs) * Real.sqrt c ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt hc'.le]

private theorem prime_sum {s s' v : ℕ} (h : Cluster x D Q U E p t j)
    (hp : p ≠ 1) (hs : s ∈ (sset x D).erase t) (hs' : s' ∈ (sset x D).erase t)
    (hv : v ∈ (vs U p t j).filter (fun v => (s*s').Coprime (p*v)))
    (hτ : ∀ c : ℕ, 0 < c → (c:ℝ) ≤ (x:ℝ)^10 → (c.divisors.card:ℝ) ≤ L x)
    (h₁ h₂ : ℤ) {a : ℂ} (ha : ‖a‖ ≤ 1) :
    ‖∑ m ∈ ks x D Q U E, a * term x Q U E p t j v s s' h₁ h₂ m‖ ≤
      (2 * L x / Real.sqrt ((U:ℝ)*D)) * (2 * (L x * F Q U * D) * L x) := by
  obtain ⟨hv,hcop⟩ := mem_filter.mp hv
  obtain ⟨hv,hpv⟩ := mem_filter.mp hv
  obtain ⟨hlo,hhi,hc,hj⟩ := hpv.resolve_left hp
  have ht := (mem_filter.mp h.ht).2.1
  have hvt := Nat.mul_pos (mem_Icc.mp hv).1 ht.pos
  have hpos := Nat.mul_pos h.hp hvt
  have hτc := hτ _ hpos (prime_modulus h.toScale h.ht hhi)
  have hT := mul_pos h.toScale.u_pos h.toScale.d_pos
  have htc : (U:ℝ)*D ≤ ((p*(v*t):ℕ):ℝ) := by
    rw [← mul_assoc]
    have htD := (mem_Ico.mp (mem_filter.mp h.ht).1).1
    exact_mod_cast Nat.mul_le_mul hlo htD
  have st {r : ℕ} (hr : r ∈ (sset x D).erase t) (hrp : r.Coprime (p*v)) :
      r.Coprime (p*(v*t)) := by
    rw [← mul_assoc]
    exact hrp.mul_right ((Nat.coprime_primes
      (mem_filter.mp (mem_erase.mp hr).2).2.1 ht).mpr (mem_erase.mp hr).1)
  have hss := Nat.coprime_mul_iff_left.mp hcop
  have hzero : 0 < L x := Real.rpow_pos_of_pos h.toScale.x_pos _
  have hf := h.toScale.f_pos
  have he := (h.kind.resolve_left (fun h' => hp h'.1)).1
  let c := p*(v*t)
  let R := ⌊L x * F Q U * D⌋₊
  have hk : ks x D Q U E = Slope.freq R := by
    rw [ks, he, Nat.cast_one, div_one]
  rw [hk]
  calc
    _ ≤ ∑ m ∈ Slope.freq R, (2 * (c.divisors.card:ℝ) / Real.sqrt ((U:ℝ)*D)) *
        Real.sqrt (c.gcd m.natAbs) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
      rw [term, ← mul_div_assoc, ← mul_assoc a, show (p:ℂ)*v*t = (c:ℂ) by
        dsimp only [c]; rw [Nat.cast_mul, Nat.cast_mul, mul_assoc]]
      apply prime_pay hT htc _ (completeP_weil (E*(2*x)) h₁ h₂ m h.hp hvt hc hj (st hs hss.1) (st hs' hss.2))
      rw [norm_mul, norm_mul]
      calc
        _ ≤ 1 * (1 * 2) := mul_le_mul ha (mul_le_mul (Wc_norm_le _) (Wh_norm_le _)
          (norm_nonneg _) zero_le_one) (by positivity) zero_le_one
        _ = _ := by norm_num
    _ ≤ _ := by
      rw [← mul_sum]
      have hR : (R:ℝ) ≤ L x * F Q U * D := Nat.floor_le (by positivity)
      have hsum := sum_sqrt_gcd c R hpos
      exact le_trans (mul_le_mul_of_nonneg_left hsum (by positivity)) (by
        dsimp only [c]
        gcongr)


private theorem prime_budget {l p u d b f z : ℝ}
    (hl : 32 ≤ l) (hp : 0 < p) (hu : 0 < u) (hd : 0 < d)
    (hf : 0 < f) (hz : 0 < z) (h : l^406 * (f*d*b^2) ≤ p^2*z) :
    2*u/p * ((2*(l*b))^2 * (2*l/z * (2*(l*f*d)*l))) ≤ p*u/l^400 := by
  have hl0 : 0 < l := by linarith
  have h' : l^400 * l^6 * (f*d*b^2) ≤ p^2*z := by
    rw [← pow_add]
    exact h
  apply (le_div_iff₀ (by positivity : 0 < l^400)).mpr
  calc
    _ = (32 * (l^400 * l^5 * (f*d*b^2))) * u / (p*z) := by ring
    _ ≤ (l * (l^400 * l^5 * (f*d*b^2))) * u / (p*z) := by gcongr
    _ = (l^400 * l^6 * (f*d*b^2)) * u / (p*z) := by ring
    _ ≤ (p^2*z) * u / (p*z) := by gcongr
    _ = _ := by field_simp

theorem fiber_prime : ∀ᶠ x : ℕ in atTop, ∀ {D Q U E p t j : ℕ},
    Cluster x D Q U E p t j → p ≠ 1 → FiberAt x D Q U E p t j (ks x D Q U E) := by
  filter_upwards [l_big 32, tau_ten] with x hl hτ
  intro D Q U E p t j h hp s s' hs hs' A hA a ha
  let V := (vs U p t j).filter fun v => (s*s').Coprime (p*v)
  let pay := (2 * L x / Real.sqrt ((U:ℝ)*D)) * (2 * (L x * F Q U * D) * L x)
  have hℓ : 0 < L x := by linarith
  have hu := h.toScale.u_pos
  have hd := h.toScale.d_pos
  have hf := h.toScale.f_pos
  have hpp : 0 < (p:ℝ) := by exact_mod_cast h.hp
  have hpay : 0 ≤ pay := by dsimp only [pay]; positivity
  have hV : (V.card:ℝ) ≤ 2 * (U:ℝ)/p :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (prime_vcard hp h.hp)
  have hD : (1:ℝ) ≤ if s = s' then (D:ℝ) else 1 := by
    split
    · exact_mod_cast h.hd
    · exact le_rfl
  calc
    _ ≤ (V.card:ℝ) * ((A.card:ℝ) * pay) := by
      unfold fiber
      refine (norm_sum_le _ _).trans ?_
      simp only [← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ (fun v hv => ?_)
      refine (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ ?_)
      intro z hz
      exact prime_sum h hp hs hs' hv hτ z.1 z.2 (ha z hz)
    _ ≤ 2 * (U:ℝ)/p * ((2*(L x * B x D Q U))^2 * pay) :=
      mul_le_mul hV (mul_le_mul_of_nonneg_right (prime_acard hA h.toScale) hpay)
        (by positivity) (by positivity)
    _ ≤ (p:ℝ)*U / (L x)^400 :=
      prime_budget hl hpp hu hd hf (Real.sqrt_pos_of_pos (mul_pos hu hd)) (prime_scale h hp)
    _ ≤ _ := by
      gcongr
      exact le_mul_of_one_le_left hpp.le hD

end
end Tri

end
