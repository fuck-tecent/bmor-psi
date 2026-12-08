import Conjectures.Goldbach.KcOmegaSliceBound.Analytic

open Finset
open KcSieve

namespace KcSlice

set_option maxHeartbeats 1000000 in
theorem main_term_rho (b : ℤ) (hb0 : b ≠ 0) (hbe : Even b) (K1 c C : ℝ) (hK1 : 0 < K1) (hc : 1 ≤ c)
    (hH : ∀ k a Y : ℕ, 1 ≤ a → Nat.Coprime a b.natAbs →
      ((Nf b a (k+1) Y).card : ℝ) ≤ K1 * CentralSelberg.singular a * (Y:ℝ) /
        (Real.log ((Y:ℝ) + 16))^2 * (Real.log (Real.log ((Y:ℝ) + 16)) + c)^k /
          (k.factorial : ℝ))
    (x r h d : ℕ) (R : ℝ) (hRd : CentralSelberg.singular d ≤ R) (hx : b.natAbs + 16 ≤ x) (hL2 : 0 < Real.log (Real.log x))
    (hr : (r:ℝ) ≤ C * Real.log (Real.log x))
    (hd0 : d ≠ 0) (hdc : Nat.Coprime d b.natAbs) (hdP : ∀ p ∈ d.primeFactors, Pb b < p)
    (hT : d * (Pb b)^r ≤ Nat.sqrt (Nat.sqrt x))
    (hle : h + 2 * ArithmeticFunction.cardFactors d ≤ r) :
    ((Nf b ((Pb b)^h * (d*d)) (r - h - 2 * ArithmeticFunction.cardFactors d + 1)
        ((x + b.natAbs) / ((Pb b)^h * (d*d)))).card : ℝ) ≤
      8 * K1 * Real.exp ((c+1) * C) * ((x:ℝ) / (Real.log x)^2) *
        ((R) / (d:ℝ)^2) *
        tS (Pb b) (Real.log (Real.log x)) (r - 2 * ArithmeticFunction.cardFactors d) h := by
  have hPp := (Pb_mem b hb0).1
  have hP3 := Pb_ge_three b hb0 hbe
  have hP3r : (3:ℝ) ≤ (Pb b : ℝ) := by exact_mod_cast hP3
  have hβ0 : 0 < b.natAbs := Int.natAbs_pos.mpr hb0
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
  have hapos : 0 < (Pb b)^h * (d*d) :=
    Nat.mul_pos (pow_pos hPp.pos h) (Nat.mul_pos hdpos hdpos)
  have hacop : Nat.Coprime ((Pb b)^h * (d*d)) b.natAbs := by
    apply Nat.Coprime.mul_left
    · exact Nat.Coprime.pow_left h
        ((Nat.Prime.coprime_iff_not_dvd hPp).mpr (Pb_not_dvd b hb0))
    · exact Nat.Coprime.mul_left hdc hdc
  have h1 := hH (r - h - 2 * ArithmeticFunction.cardFactors d) ((Pb b)^h * (d*d))
    ((x + b.natAbs) / ((Pb b)^h * (d*d))) hapos hacop
  have hsing : CentralSelberg.singular ((Pb b)^h * (d*d)) ≤
      (if h = 0 then 1 else ((Pb b:ℝ)-1)/((Pb b:ℝ)-2)) * R := by
    have s1 := singular_mul_le ((Pb b)^h) (d*d) (pow_pos hPp.pos h).ne'
      (Nat.mul_pos hdpos hdpos).ne'
    rw [singular_sq d hd0] at s1
    have s2 := singular_prime_pow_le (Pb b) h hPp hP3
    have hw : (0:ℝ) ≤ (if h = 0 then 1 else ((Pb b:ℝ)-1)/((Pb b:ℝ)-2)) := by
      have hg := g_ge_one (Pb b) hP3
      split_ifs <;> linarith
    exact s1.trans (mul_le_mul s2 hRd (by have := CentralSelberg.singular_one_le d; linarith) hw)
  have hw0 : (0:ℝ) ≤ (if h = 0 then 1 else ((Pb b:ℝ)-1)/((Pb b:ℝ)-2)) := by
    have hg := g_ge_one (Pb b) hP3
    split_ifs <;> linarith
  have hρ0 : 0 ≤ R := by have := CentralSelberg.singular_one_le d; linarith
  -- sizes
  have ha_le : (Pb b)^h * (d*d) ≤ Nat.sqrt (Nat.sqrt x) * Nat.sqrt (Nat.sqrt x) := by
    have hPhr : (Pb b)^h ≤ (Pb b)^r := Nat.pow_le_pow_right hPp.pos (by omega)
    calc (Pb b)^h * (d*d) ≤ (Pb b)^r * (d*d) := Nat.mul_le_mul_right _ hPhr
      _ = (d * (Pb b)^r) * d := by ring
      _ ≤ (d * (Pb b)^r) * (d * (Pb b)^r) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right d (pow_pos hPp.pos r))
      _ ≤ _ := Nat.mul_le_mul hT hT
  have hTT : Nat.sqrt (Nat.sqrt x) * Nat.sqrt (Nat.sqrt x) ≤ Nat.sqrt x := by
    have := Nat.sqrt_le' (Nat.sqrt x)
    rwa [sq] at this
  have hSS : Nat.sqrt x * Nat.sqrt x ≤ x := by
    have := Nat.sqrt_le' x
    rwa [sq] at this
  have haa : ((Pb b)^h * (d*d)) * ((Pb b)^h * (d*d)) ≤ x :=
    (Nat.mul_le_mul (ha_le.trans hTT) (ha_le.trans hTT)).trans hSS
  have hYle : (x + b.natAbs) / ((Pb b)^h * (d*d)) ≤ x + b.natAbs := Nat.div_le_self _ _
  have hYmul : (x + b.natAbs) / ((Pb b)^h * (d*d)) * ((Pb b)^h * (d*d)) ≤ x + b.natAbs :=
    Nat.div_mul_le_self _ _
  have hYlt : x + b.natAbs <
      ((x + b.natAbs) / ((Pb b)^h * (d*d)) + 1) * ((Pb b)^h * (d*d)) := by
    have h4 := Nat.div_add_mod (x + b.natAbs) ((Pb b)^h * (d*d))
    have h5 := Nat.mod_lt (x + b.natAbs) hapos
    nlinarith
  have hk' : r - 2 * ArithmeticFunction.cardFactors d - h =
      r - h - 2 * ArithmeticFunction.cardFactors d := by omega
  have hkr : r - h - 2 * ArithmeticFunction.cardFactors d ≤ r := by omega
  have haR : (((Pb b)^h * (d*d) : ℕ) : ℝ) = (Pb b : ℝ)^h * ((d:ℝ) * (d:ℝ)) := by push_cast; ring
  unfold tS
  rw [hk']
  -- introduce plain names for the long subterms
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = (Pb b)^h * (d*d) := ⟨_, rfl⟩
  rw [← ha] at h1 hapos haa hYle hYmul hYlt haR hsing ⊢
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ, Y = (x + b.natAbs) / a := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = r - h - 2 * ArithmeticFunction.cardFactors d := ⟨_, rfl⟩
  rw [← hY] at h1 hYle hYmul hYlt ⊢
  rw [← hk] at h1 hkr ⊢
  have hxr : (16:ℝ) ≤ (x:ℝ) := by exact_mod_cast (by omega : 16 ≤ x)
  have hβx : (b.natAbs : ℝ) + 16 ≤ (x:ℝ) := by exact_mod_cast hx
  have hβn : (0:ℝ) ≤ (b.natAbs : ℝ) := Nat.cast_nonneg _
  have haRpos : (0:ℝ) < (a:ℝ) := by exact_mod_cast hapos
  have haaR : (a:ℝ) * (a:ℝ) ≤ (x:ℝ) := by exact_mod_cast haa
  have hYn : (0:ℝ) ≤ (Y:ℝ) := Nat.cast_nonneg Y
  have hYleR : (Y:ℝ) ≤ (x:ℝ) + (b.natAbs:ℝ) := by exact_mod_cast hYle
  have hYmulR : (Y:ℝ) * (a:ℝ) ≤ (x:ℝ) + (b.natAbs:ℝ) := by exact_mod_cast hYmul
  have hYltR : (x:ℝ) + (b.natAbs:ℝ) < ((Y:ℝ) + 1) * (a:ℝ) := by exact_mod_cast hYlt
  have hL1 : 1 < Real.log (x:ℝ) := by
    by_contra hneg
    rw [not_lt] at hneg
    have h0 : 0 ≤ Real.log (x:ℝ) := Real.log_natCast_nonneg x
    have := Real.log_nonpos h0 hneg
    linarith
  have hLpos : 0 < Real.log (x:ℝ) := by linarith
  -- (y)
  have hy : (Y:ℝ) ≤ 2 * (x:ℝ) / (a:ℝ) := by
    rw [le_div_iff₀ haRpos]
    linarith
  -- (D)
  have hxY : (x:ℝ) ≤ ((Y:ℝ) + 16)^2 := by
    have h_a : (x:ℝ) < ((Y:ℝ) + 16) * (a:ℝ) := by
      have h5 : ((Y:ℝ) + 1) * (a:ℝ) ≤ ((Y:ℝ) + 16) * (a:ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) haRpos.le
      linarith
    have h6 : (x:ℝ) * (x:ℝ) < (((Y:ℝ) + 16) * (a:ℝ)) * (((Y:ℝ) + 16) * (a:ℝ)) :=
      mul_self_lt_mul_self (by linarith) h_a
    have h7 : (x:ℝ) * ((a:ℝ) * (a:ℝ)) ≤ (x:ℝ) * (x:ℝ) :=
      mul_le_mul_of_nonneg_left haaR (by linarith)
    have e8 : (((Y:ℝ) + 16) * (a:ℝ)) * (((Y:ℝ) + 16) * (a:ℝ)) =
        ((Y:ℝ) + 16)^2 * ((a:ℝ) * (a:ℝ)) := by ring
    rw [e8] at h6
    have h8 : (x:ℝ) * ((a:ℝ) * (a:ℝ)) < ((Y:ℝ) + 16)^2 * ((a:ℝ) * (a:ℝ)) := by linarith
    exact le_of_lt (lt_of_mul_lt_mul_right h8 (by positivity))
  have h16 := log_sixteen_gt
  have hD2 : 2 < Real.log ((Y:ℝ) + 16) := by
    have : Real.log 16 ≤ Real.log ((Y:ℝ) + 16) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hDL : Real.log (x:ℝ) / 2 ≤ Real.log ((Y:ℝ) + 16) := by
    have h9 : Real.log (x:ℝ) ≤ Real.log (((Y:ℝ) + 16)^2) := Real.log_le_log (by linarith) hxY
    rw [Real.log_pow] at h9
    push_cast at h9
    linarith
  have hDinv : 1 / (Real.log ((Y:ℝ) + 16))^2 ≤ 1 / (Real.log (x:ℝ) / 2)^2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by linarith) hDL 2)
  -- (LL)
  have hDle : Real.log ((Y:ℝ) + 16) ≤ 2 * Real.log (x:ℝ) := by
    have h10 : (Y:ℝ) + 16 ≤ (x:ℝ)^2 := by
      have h14 := mul_le_mul_of_nonneg_right hxr (by linarith : (0:ℝ) ≤ (x:ℝ))
      rw [sq]
      linarith
    have h11 : Real.log ((Y:ℝ) + 16) ≤ Real.log ((x:ℝ)^2) := Real.log_le_log (by linarith) h10
    rw [Real.log_pow] at h11
    push_cast at h11
    linarith
  have hLLle : Real.log (Real.log ((Y:ℝ) + 16)) ≤ Real.log (Real.log (x:ℝ)) + 1 := by
    have h12 : Real.log (Real.log ((Y:ℝ) + 16)) ≤ Real.log (2 * Real.log (x:ℝ)) :=
      Real.log_le_log (by linarith) hDle
    rw [Real.log_mul (by norm_num) hLpos.ne'] at h12
    have h13 := Real.log_two_lt_d9
    linarith
  have hLL0 : 0 ≤ Real.log (Real.log ((Y:ℝ) + 16)) := Real.log_nonneg (by linarith)
  have hkC : (k:ℝ) ≤ C * Real.log (Real.log x) := by
    have : (k:ℝ) ≤ (r:ℝ) := by exact_mod_cast hkr
    linarith
  have hpw := pow_shift (Real.log (Real.log x)) (c+1) C hL2 (by linarith) k hkC
  have hpw2 : (Real.log (Real.log ((Y:ℝ) + 16)) + c)^k ≤
      Real.exp ((c+1) * C) * (Real.log (Real.log x))^k := by
    refine le_trans (pow_le_pow_left₀ (by linarith) ?_ k) hpw
    linarith
  have hfac : (0:ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hq : (Real.log (Real.log ((Y:ℝ) + 16)) + c)^k / (k.factorial : ℝ) ≤
      Real.exp ((c+1) * C) * (Real.log (Real.log x))^k / (k.factorial : ℝ) :=
    div_le_div_of_nonneg_right hpw2 hfac.le
  have hq0 : 0 ≤ (Real.log (Real.log ((Y:ℝ) + 16)) + c)^k / (k.factorial : ℝ) :=
    div_nonneg (pow_nonneg (by linarith) k) hfac.le
  have hYD : (Y:ℝ) / (Real.log ((Y:ℝ) + 16))^2 ≤
      (2 * (x:ℝ) / (a:ℝ)) * (1 / (Real.log (x:ℝ) / 2)^2) := by
    have e : (Y:ℝ) / (Real.log ((Y:ℝ) + 16))^2 = (Y:ℝ) * (1 / (Real.log ((Y:ℝ) + 16))^2) := by
      ring
    rw [e]
    exact mul_le_mul hy hDinv (by positivity) (by positivity)
  have hYD0 : 0 ≤ (Y:ℝ) / (Real.log ((Y:ℝ) + 16))^2 := by positivity
  have hsing0 : 0 ≤ CentralSelberg.singular a := by
    have := CentralSelberg.singular_one_le a
    linarith
  have hs'0 : 0 ≤ (if h = 0 then 1 else ((Pb b:ℝ)-1)/((Pb b:ℝ)-2)) *
      R := mul_nonneg hw0 hρ0
  have hy'0 : 0 ≤ (2 * (x:ℝ) / (a:ℝ)) * (1 / (Real.log (x:ℝ) / 2)^2) := by positivity
  have hstep : K1 * CentralSelberg.singular a * ((Y:ℝ) / (Real.log ((Y:ℝ) + 16))^2) *
      ((Real.log (Real.log ((Y:ℝ) + 16)) + c)^k / (k.factorial : ℝ)) ≤
      K1 * ((if h = 0 then 1 else ((Pb b:ℝ)-1)/((Pb b:ℝ)-2)) *
        R) *
        ((2 * (x:ℝ) / (a:ℝ)) * (1 / (Real.log (x:ℝ) / 2)^2)) *
        (Real.exp ((c+1) * C) * (Real.log (Real.log x))^k / (k.factorial : ℝ)) := by
    apply mul_le_mul _ hq hq0 (by positivity)
    apply mul_le_mul _ hYD hYD0 (by positivity)
    exact mul_le_mul_of_nonneg_left hsing hK1.le
  have hPh0 : (Pb b : ℝ)^h ≠ 0 := by
    have : (0:ℝ) < (Pb b : ℝ)^h := by positivity
    exact this.ne'
  have hdr0 : (d:ℝ) ≠ 0 := by exact_mod_cast hd0
  have halg := main_alg K1 (if h = 0 then 1 else ((Pb b:ℝ)-1)/((Pb b:ℝ)-2))
    (R) (x:ℝ)
    ((Pb b : ℝ)^h) (d:ℝ) (Real.log (x:ℝ)) (Real.exp ((c+1) * C))
    ((Real.log (Real.log x))^k) (k.factorial : ℝ) hPh0 hdr0 hLpos.ne' hfac.ne'
  rw [haR] at hstep
  rw [halg] at hstep
  calc ((Nf b a (k+1) Y).card : ℝ)
      ≤ K1 * CentralSelberg.singular a * (Y:ℝ) / (Real.log ((Y:ℝ) + 16))^2 *
          (Real.log (Real.log ((Y:ℝ) + 16)) + c)^k / (k.factorial : ℝ) := h1
    _ = K1 * CentralSelberg.singular a * ((Y:ℝ) / (Real.log ((Y:ℝ) + 16))^2) *
          ((Real.log (Real.log ((Y:ℝ) + 16)) + c)^k / (k.factorial : ℝ)) := by ring
    _ ≤ _ := hstep


end KcSlice
