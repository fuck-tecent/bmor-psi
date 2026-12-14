import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticCompletion

noncomputable section
open Finset Polynomial
open AnalyticNumberTheory.ExponentialSums
open KawadaWooley.QuarticMinor KawadaWooley.QuarticCompletion

namespace KawadaWooley.CubicWeyl

private theorem sum_residues {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    ∑ z : ZMod q, f z = ∑ n ∈ Ioc 0 q, f ((n-1:ℕ):ZMod q) := by
  symm
  apply sum_bij (fun n _ => ((n-1:ℕ):ZMod q)) (fun _ _ => mem_univ _)
  · intro n hn m hm he
    obtain ⟨hn1,hn2⟩ := mem_Ioc.mp hn
    obtain ⟨hm1,hm2⟩ := mem_Ioc.mp hm
    have h := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (by omega : n-1<q), ZMod.val_natCast_of_lt (by omega : m-1<q)] at h
    omega
  · intro z _
    refine ⟨z.val+1,mem_Ioc.mpr ⟨by omega,z.val_lt⟩,by simp⟩
  · intro _ _; rfl

private def shiftPoly (θ h t : ℝ) : ℝ[X] :=
    C (4*θ*h)*X^3 + C (θ*(-12*h+6*h^2))*X^2 + C (θ*(12*h-12*h^2+4*h^3)+t)*X +
      C (θ*(-4*h+6*h^2-4*h^3+h^4)-t)

private theorem shiftPoly_eval (θ t : ℝ) (h : ℤ) (x : ℝ) :
    (shiftPoly θ h t).eval x = cubic θ h (x-1) + t*(x-1) := by
  simp [shiftPoly,cubic]
  ring

private theorem shiftPoly_degree (θ h t : ℝ) : (shiftPoly θ h t).natDegree ≤ 3 := by
  unfold shiftPoly
  compute_degree

private theorem shiftPoly_coeff (θ h t : ℝ) : (shiftPoly θ h t).coeff 3 = 4*θ*h := by
  norm_num only [shiftPoly,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,ite_false,ite_true,
    Nat.reduceEqDiff, mul_one,mul_zero,add_zero]

private theorem coeff_integrand {q : ℕ} [NeZero q] (a h : ℤ) (b : ZMod q) (k : ℕ) :
    ZMod.stdAddChar (-((k:ZMod q)*b)) • rationalPhase (q := q) a h k =
      e (cubic ((a:ℝ)/q) h k + ((-b).val:ℝ)/q*k) := by
  have he : -((k:ZMod q)*b) = (-b)*(k:ZMod q) := by ring
  rw [he,linearPhase_integer,rationalPhase_integer,smul_eq_mul,e_add,mul_comm]

private theorem complete_as_weyl {q : ℕ} [NeZero q] (a h : ℤ) (b : ZMod q) :
    completeCoeff a h b = ∑ n ∈ Ioc 0 q, e ((shiftPoly ((a:ℝ)/q) h (((-b).val:ℝ)/q)).eval n) := by
  let f := fun z : ZMod q => ZMod.stdAddChar (-(z*b)) • rationalPhase a h z
  calc completeCoeff a h b = ∑ z, f z := ZMod.dft_apply _ _
       _ = ∑ n ∈ Ioc 0 q, f ((n-1:ℕ):ZMod q) := sum_residues f
       _ = _ := by
         apply sum_congr rfl
         intro n hn
         calc f ((n-1:ℕ):ZMod q) = e (cubic ((a:ℝ)/q) h (n-1:ℕ) + ((-b).val:ℝ)/q*(n-1:ℕ)) :=
             coeff_integrand a h b (n-1)
           _ = _ := by rw [shiftPoly_eval,Nat.cast_sub (mem_Ioc.mp hn).1,Nat.cast_one]

/-- Weyl bound for every twisted complete shifted cubic, in terms of the reduced denominator
of its leading coefficient. -/
theorem coefficient_reduced {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (a h : ℤ) (b : ZMod q) (u : ℤ) (d : ℕ),
      0 < d → u.natAbs.Coprime d → 4*((a:ℝ)/q)*h = (u:ℝ)/d →
      ‖completeCoeff a h b‖ ≤ C*(q:ℝ)^(1+ε)*
        ((d:ℝ)⁻¹ + (q:ℝ)⁻¹ + (d:ℝ)*(q:ℝ)^(-(3:ℝ)))^(1/4:ℝ) := by
  obtain ⟨C,hC,hw⟩ := weyl_inequality (k := 3) (by decide) hε
  refine ⟨C,hC,?_⟩
  intro q hq0 a h b u d hd hcop he
  let θ := (a:ℝ)/q
  let t := ((-b).val:ℝ)/q
  have hcoeff : |(shiftPoly θ h t).coeff 3-(u:ℝ)/d| ≤ 1/(d:ℝ)^2 := by
    rw [shiftPoly_coeff,show 4*θ*(h:ℝ) = (u:ℝ)/d from he,sub_self,abs_zero]
    positivity
  have h := hw (shiftPoly θ h t) (shiftPoly_degree ..) u d hd hcop hcoeff 0 q (NeZero.pos q)
  rw [complete_as_weyl]
  norm_num only [zero_add, Nat.cast_ofNat, Int.reduceSub, zpow_neg,zpow_ofNat,
    Nat.reducePow,one_div] at h ⊢
  exact h


/-- Uniform in the linear twist. No coprimality is required of the numerator. -/
theorem coefficient_gcd {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (a h : ℤ) (b : ZMod q),
      ‖completeCoeff a h b‖ ≤ C*(q:ℝ)^(3/4+ε)*(((4*a*h).natAbs.gcd q:ℕ):ℝ)^(1/4:ℝ) := by
  obtain ⟨C,hC,hw⟩ := coefficient_reduced hε
  refine ⟨C*(3:ℝ)^(1/4:ℝ),by positivity,?_⟩
  intro q hq0 a h b
  let k := (4*a*h:ℤ)
  let g := k.natAbs.gcd q
  have hq : 0 < q := NeZero.pos q
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hq
  have heq : k.gcd (q:ℤ) = g := by simp [Int.gcd_def,g]
  obtain ⟨u,v,hcop,hk,hv⟩ := Int.exists_gcd_one (m := k) (n := (q:ℤ)) (heq ▸ hg)
  rw [heq] at hk hv
  have hv0 : 0 < v := by
    by_contra! hn
    have ht := mul_nonpos_of_nonpos_of_nonneg hn (Int.natCast_nonneg g)
    omega
  let d := v.toNat
  have hvd : (d:ℤ) = v := Int.toNat_of_nonneg hv0.le
  have hd : 0 < d := by dsimp [d]; omega
  have hc : u.natAbs.Coprime d := by rw [← hvd,Int.gcd_def] at hcop; simpa [Nat.Coprime] using hcop
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hg' : (0:ℝ) < g := Nat.cast_pos.mpr hg
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hkd : (k:ℝ) = (u:ℝ)*g := by exact_mod_cast hk
  have hqd : (q:ℝ) = (d:ℝ)*g := by rw [← hvd] at hv; exact_mod_cast hv
  have hf : 4*((a:ℝ)/q)*h = (u:ℝ)/d := by
    dsimp [k] at hkd
    push_cast at hkd
    field_simp
    rw [hqd]
    nlinarith only [congrArg (fun x : ℝ => x*d) hkd]
  have hbound := hw a h b u d hd hc hf
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hg1 : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hdq : (d:ℝ) ≤ q := by rw [hqd]; nlinarith [mul_nonneg hd'.le (sub_nonneg.mpr hg1)]
  have hinv : (q:ℝ)⁻¹ ≤ (d:ℝ)⁻¹ := inv_anti₀ hd' hdq
  have ht : (d:ℝ)*(q:ℝ)^(-(3:ℝ)) ≤ (d:ℝ)⁻¹ := by
    rw [Real.rpow_neg hq'.le,show (q:ℝ)^(3:ℝ) = (q:ℝ)^3 by norm_num,← div_eq_mul_inv,← one_div]
    apply (div_le_div_iff₀ (pow_pos hq' 3) hd').mpr
    nlinarith [mul_le_mul hdq hdq hd'.le hq'.le,mul_nonneg (sq_nonneg (q:ℝ)) (sub_nonneg.mpr hq1)]
  have hbr : (d:ℝ)⁻¹+(q:ℝ)⁻¹+(d:ℝ)*(q:ℝ)^(-(3:ℝ)) ≤ 3*g/q := by
    have he : (g:ℝ)/q = (d:ℝ)⁻¹ := by rw [hqd]; field_simp
    rw [mul_div_assoc,he]
    linarith
  apply hbound.trans
  calc _ ≤ C*(q:ℝ)^(1+ε)*(3*g/(q:ℝ))^(1/4:ℝ) := by
           exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbr (by norm_num)) (by positivity)
       _ = _ := by
           rw [Real.div_rpow (by positivity) hq'.le,Real.mul_rpow (by norm_num) hg'.le]
           have hp := Real.rpow_sub hq' (1+ε) (1/4)
           rw [show 1+ε-1/4 = 3/4+ε by ring] at hp
           dsimp only [g,k] at *
           rw [hp]
           ring


open KawadaWooley.QuarticResonant KawadaWooley.QuarticDifference KawadaWooley.QuarticPruning

def mainTerm {q : ℕ} [NeZero q] (a : ℤ) (P W β : ℝ) : ℂ :=
  ∑ h ∈ allowedShifts P W, (q:ℂ)⁻¹ * completeCoeff a h (0:ZMod q) * shiftSum P β h

private theorem gcd_le {q : ℕ} (hq : 0 < q) (a h : ℤ) (ha : a.natAbs.Coprime q) :
    (4*a*h).natAbs.gcd q ≤ 4*(q.gcd h.natAbs) := by
  have he : (4*a*h).natAbs = a.natAbs*(4*h.natAbs) := by simp [Int.natAbs_mul]; ring
  rw [he,Nat.Coprime.gcd_mul_left_cancel _ ha]
  have hdiv := gcd_mul_dvd_mul_gcd q 4 h.natAbs
  change q.gcd (4*h.natAbs) ∣ q.gcd 4 * q.gcd h.natAbs at hdiv
  have hpos := Nat.gcd_pos_of_pos_left h.natAbs hq
  have hpos4 := Nat.gcd_pos_of_pos_left 4 hq
  rw [Nat.gcd_comm]
  exact (Nat.le_of_dvd (Nat.mul_pos hpos4 hpos) hdiv).trans
    (Nat.mul_le_mul_right _ (Nat.le_of_dvd (by decide : 0<4) (Nat.gcd_dvd_right q 4)))

/-- Summed completion error, uniform over all shifts. -/
theorem kernel_completion {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q H : ℕ} [NeZero q] (a : ℤ), a.natAbs.Coprime q →
      ∀ {P W β : ℝ}, 0 < P → 0 ≤ β → ⌊cutoff P W⌋ ≤ (H:ℤ) → β*H*P^2*q ≤ 1/100 →
      ‖shortKernel P W ((a:ℝ)/q+β)-mainTerm (q := q) a P W β‖ ≤
        C*(q:ℝ)^(3/4+ε)*(1+Real.log q)*H*(q.divisors.card:ℝ)*(1+Real.log H) := by
  obtain ⟨C,hC,hweyl⟩ := coefficient_gcd hε
  refine ⟨32*C,by positivity,?_⟩
  intro q H hq0 a hcop P W β hP hβ hcut hsmall
  let S := allowedShifts P W
  let U := C*(q:ℝ)^(3/4+ε)
  let L := 1+Real.log (q:ℝ)
  have hq : 0 < q := NeZero.pos q
  have hL : 0 ≤ L := by dsimp [L]; linarith [Real.log_nonneg (show 1 ≤ (q:ℝ) by exact_mod_cast hq)]
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hn (h : ℤ) (hh : h ∈ S) : h ≠ 0 ∧ h.natAbs ≤ H := by
    obtain ⟨h0,hb⟩ := mem_erase.mp hh
    obtain ⟨hl,hu⟩ := mem_Icc.mp hb
    exact ⟨h0,by omega⟩
  have hh (h : ℤ) (hm : h ∈ S) : ‖shiftSum P ((a:ℝ)/q+β) h -
        (q:ℂ)⁻¹*completeCoeff a h (0:ZMod q)*shiftSum P β h‖ ≤
      (16*U*L)*(q.gcd h.natAbs:ℝ) := by
    let g := (4*a*h).natAbs.gcd q
    have hg : 1 ≤ (g:ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_right (4*a*h).natAbs hq
    have hg' : (g:ℝ)^(1/4:ℝ) ≤ 4*(q.gcd h.natAbs:ℝ) := by
      calc _ ≤ (g:ℝ) := by simpa using Real.rpow_le_rpow_of_exponent_le hg (by norm_num : (1/4:ℝ) ≤ 1)
           _ ≤ _ := by exact_mod_cast gcd_le hq a h hcop
    have hc : |(h:ℝ)| ≤ H := by
      rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
      exact_mod_cast (hn h hm).2
    have hs := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hβ)
      (sq_nonneg P)) (Nat.cast_nonneg q)).trans hsmall
    have hm' (b : ZMod q) (_ : b ≠ 0) : ‖completeCoeff a h b‖ ≤ U*(4*(q.gcd h.natAbs:ℝ)) :=
      (hweyl a h b).trans (mul_le_mul_of_nonneg_left hg' hU)
    exact (complete_error a h hP hβ hs hm' (by positivity)).trans_eq (by dsimp [L]; ring)
  rw [kernel_as_slices,mainTerm,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have hgcd := sum_gcd_damped (H := H) hq (le_rfl : (0:ℝ) ≤ 0)
  simp only [zero_mul,add_zero,div_one] at hgcd
  have hsum := sum_abs_shifts hn (fun n => (q.gcd n:ℝ)) (fun _ => Nat.cast_nonneg _)
  calc _ ≤ ∑ h ∈ S, (16*U*L)*(q.gcd h.natAbs:ℝ) := sum_le_sum hh
       _ = (16*U*L)*∑ h ∈ S, (q.gcd h.natAbs:ℝ) := (mul_sum ..).symm
       _ ≤ (16*U*L)*(2*((H:ℝ)*(q.divisors.card:ℝ)*(1+Real.log H))) :=
         mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left hgcd (by norm_num))) (by positivity)
       _ = _ := by dsimp [U,L]; ring


/-- For q,H ≤ X the total nonzero Fourier-mode error has the same exponent as the minor-arc bound. -/
theorem completion_power {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q H : ℕ} [NeZero q] (a : ℤ), a.natAbs.Coprime q → 0 < H →
      ∀ {P W β X : ℝ}, 0 < P → 0 ≤ β → (q:ℝ) ≤ X → (H:ℝ) ≤ X →
        ⌊cutoff P W⌋ ≤ (H:ℤ) → β*H*P^2*q ≤ 1/100 →
        ‖shortKernel P W ((a:ℝ)/q+β)-mainTerm (q := q) a P W β‖ ≤ C*H*X^(3/4+ε) := by
  let δ := ε/4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨C,hC,hw⟩ := kernel_completion hδ
  obtain ⟨D,hD,hdiv⟩ := card_divisors_le_rpow hδ
  let A := 1+δ⁻¹
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨C*A*D*A,by positivity,?_⟩
  intro q H hq0 a ha hH P W β X hP hβ hqX hHX hcut hsmall
  have hq : 0 < q := NeZero.pos q
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hH1 : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have hX : 0 < X := lt_of_lt_of_le zero_lt_one (hq1.trans hqX)
  have hlog (n : ℕ) (hn : 1 ≤ (n:ℝ)) (hnX : (n:ℝ) ≤ X) : 1+Real.log n ≤ A*X^δ := by
    have hh := Real.log_le_rpow_div (Nat.cast_nonneg n) hδ
    have hpow := Real.rpow_le_rpow (Nat.cast_nonneg n) hnX hδ.le
    have hXδ := Real.one_le_rpow (hn.trans hnX) hδ.le
    dsimp [A]
    rw [div_eq_mul_inv] at hh
    nlinarith [mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr hδ.le)]
  have hqpow := Real.rpow_le_rpow (Nat.cast_nonneg q) hqX (by linarith : 0 ≤ 3/4+δ)
  have hτ := (hdiv q hq).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (Nat.cast_nonneg q) hqX hδ.le) hD.le)
  have hg := hw a ha hP hβ hcut hsmall
  apply hg.trans
  calc _ ≤ C*X^(3/4+δ)*(A*X^δ)*H*(D*X^δ)*(A*X^δ) := by
            have h1 := mul_le_mul_of_nonneg_left hqpow hC.le
            have h2 := mul_le_mul h1 (hlog q hq1 hqX) (by linarith [Real.log_nonneg hq1]) (by positivity)
            have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg H)
            have h4 := mul_le_mul h3 hτ (Nat.cast_nonneg _) (by positivity)
            exact mul_le_mul h4 (hlog H hH1 hHX) (by linarith [Real.log_nonneg hH1]) (by positivity)
       _ = (C*A*D*A)*H*((X^(3/4+δ)*X^δ)*X^δ*X^δ) := by ring
       _ = _ := by
            rw [← Real.rpow_add hX,← Real.rpow_add hX,← Real.rpow_add hX]
            congr 2
            dsimp [δ]
            ring


/-- The untwisted mode inherits the individual h-damping. This isolates the precise arithmetic
bound on its complete cubic coefficient needed by the logarithmic pruning integral. -/
theorem mainTerm_envelope {q H : ℕ} [NeZero q] (a : ℤ) {P W β K : ℝ}
    (hP : 0 < P) (hβ : 0 ≤ β) (hK : 0 ≤ K)
    (hcut : ⌊cutoff P W⌋ ≤ (H:ℤ)) (hsmall : β*H*P^2 ≤ 1/100)
    (hcoeff : ∀ h ∈ allowedShifts P W, ‖completeCoeff a h (0:ZMod q)‖ ≤ K*(q.gcd h.natAbs:ℝ)) :
    ‖mainTerm (q := q) a P W β‖ ≤
      (8*K/q)*∑ n ∈ Icc 1 H, (q.gcd n:ℝ)*P/(1+β*n*P^3) := by
  let S := allowedShifts P W
  let f := fun n : ℕ => (q.gcd n:ℝ)*P/(1+β*n*P^3)
  have hf (n : ℕ) : 0 ≤ f n := by dsimp [f]; positivity
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hn (h : ℤ) (hh : h ∈ S) : h ≠ 0 ∧ h.natAbs ≤ H := by
    obtain ⟨h0,hb⟩ := mem_erase.mp hh
    obtain ⟨hl,hu⟩ := mem_Icc.mp hb
    exact ⟨h0,by omega⟩
  unfold mainTerm
  apply (norm_sum_le _ _).trans
  calc _ ≤ ∑ h ∈ S, (4*K/q)*f h.natAbs := by
           apply sum_le_sum
           intro h hh
           have hc : |(h:ℝ)| ≤ H := by
             rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
             exact_mod_cast (hn h hh).2
           have hs := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hβ)
             (sq_nonneg P)).trans hsmall
           rw [norm_mul,norm_mul]
           have hnorm : ‖(q:ℂ)⁻¹‖ = (q:ℝ)⁻¹ := by simp
           rw [hnorm]
           apply (mul_le_mul (mul_le_mul_of_nonneg_left (hcoeff h hh) (by positivity))
             (central_slice hP hβ h hs) (norm_nonneg _) (by positivity)).trans_eq
           dsimp [f]
           rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
           ring
       _ = (4*K/q)*∑ h ∈ S, f h.natAbs := (mul_sum ..).symm
       _ ≤ (4*K/q)*(2*∑ n ∈ Icc 1 H, f n) :=
           mul_le_mul_of_nonneg_left (sum_abs_shifts hn f hf) (by positivity)
       _ = _ := by dsimp [f]; ring


/-- An unconditional major-arc bound with a quarter-power saving in the main term
at every denominator, and the full desired three-quarter power in the error. -/
theorem kernel_weyl_major {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q H : ℕ} [NeZero q] (a : ℤ), a.natAbs.Coprime q → 0 < H →
      ∀ {P W β X : ℝ}, 0 < P → 0 ≤ β → (q:ℝ) ≤ X → (H:ℝ) ≤ X →
        ⌊cutoff P W⌋ ≤ (H:ℤ) → β*H*P^2*q ≤ 1/100 →
        ‖shortKernel P W ((a:ℝ)/q+β)‖ ≤ C * ((q:ℝ)^(-1/4+ε) *
          (∑ n ∈ Icc 1 H,(q.gcd n:ℝ)*P/(1+β*n*P^3)) + H*X^(3/4+ε)) := by
  obtain ⟨D,hD,hd⟩ := coefficient_gcd hε
  obtain ⟨E,hE,he⟩ := completion_power hε
  refine ⟨max (32*D) E,lt_of_lt_of_le hE (le_max_right _ _),?_⟩
  intro q H hq0 a ha hH P W β X hP hβ hqX hHX hcut hsmall
  have hq : 0 < q := NeZero.pos q
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hX := lt_of_lt_of_le hq' hqX
  have hmajor (h : ℤ) (_ : h ∈ allowedShifts P W) :
      ‖completeCoeff a h (0:ZMod q)‖ ≤ (4*D*(q:ℝ)^(3/4+ε))*(q.gcd h.natAbs:ℝ) := by
    have hg : 1 ≤ (((4*a*h).natAbs.gcd q:ℕ):ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_right (4*a*h).natAbs hq
    have hgb := (Real.rpow_le_self_of_one_le hg (by norm_num : (1/4:ℝ) ≤ 1)).trans
      (show (((4*a*h).natAbs.gcd q:ℕ):ℝ) ≤ 4*(q.gcd h.natAbs:ℝ) by exact_mod_cast gcd_le hq a h ha)
    exact (hd a h 0).trans ((mul_le_mul_of_nonneg_left hgb (by positivity)).trans_eq (by ring))
  have hβ' : β*H*P^2 ≤ 1/100 := (le_mul_of_one_le_right (by positivity) hq1).trans hsmall
  have hm := mainTerm_envelope a hP hβ (by positivity) hcut hβ' hmajor
  have hr := he a ha hH hP hβ hqX hHX hcut hsmall
  let F := ∑ n ∈ Icc 1 H,(q.gcd n:ℝ)*P/(1+β*n*P^3)
  have hF : 0 ≤ F := sum_nonneg (fun _ _ => by positivity)
  have hf : 8*(4*D*(q:ℝ)^(3/4+ε))/q = (32*D)*(q:ℝ)^(-1/4+ε) := by
    rw [show -1/4+ε = (3/4+ε)-1 by ring,Real.rpow_sub hq',Real.rpow_one]
    ring
  rw [hf] at hm
  have h0 := norm_sub_le (shortKernel P W ((a:ℝ)/q+β)-mainTerm (q := q) a P W β) (-mainTerm (q := q) a P W β)
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at h0
  apply (h0.trans (add_le_add hr hm)).trans
  change E*H*X^(3/4+ε)+(32*D)*(q:ℝ)^(-1/4+ε)*F ≤ _
  rw [mul_add]
  calc _ = (32*D)*((q:ℝ)^(-1/4+ε)*F)+E*(H*X^(3/4+ε)) := by ring
       _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
         (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end KawadaWooley.CubicWeyl
