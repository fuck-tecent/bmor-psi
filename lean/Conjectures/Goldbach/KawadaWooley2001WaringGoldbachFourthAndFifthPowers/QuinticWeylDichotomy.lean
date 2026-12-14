import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.Library.LinearAndWeyl
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticWeylCompletion
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticWeightSum

section
namespace KawadaWooley.QuinticMonomial
open Finset Polynomial AnalyticNumberTheory.ExponentialSums
noncomputable section

set_option maxHeartbeats 1600000 in
/-- Weyl's bound in the range of large Dirichlet denominators, uniformly over shorter intervals. -/
theorem large_denominator {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P θ : ℝ} {q A L : ℕ} (a : ℤ), 1 ≤ P →
      P ≤ (q:ℝ) → (q:ℝ) ≤ 162*P^4 → (L:ℝ) ≤ 2*P → a.natAbs.Coprime q →
      |θ - (a:ℝ)/q| ≤ 1/(q:ℝ)^2 →
      ‖∑ n ∈ Ioc A (A+L), e (θ*(n:ℝ)^5)‖ ≤ C*P^(15/16+ε) := by
  obtain ⟨C,hC,hw⟩ := weyl_inequality (k := 5) (by decide) hε
  refine ⟨C*(2:ℝ)^ε*(430080:ℝ)^(1/16:ℝ),by positivity,?_⟩
  intro P θ q A L a hP hqlo hqhi hLP hcop happ
  have hp0 : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hq : 0 < (q:ℝ) := hp0.trans_le hqlo
  by_cases hz : L=0
  · subst L; simp; positivity
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
  let f : ℝ[X] := monomial 5 θ
  have hd : f.natDegree ≤ 5 := natDegree_monomial_le _
  have hc : f.coeff 5 = θ := by simp [f]
  have hs := hw f hd a q (Nat.cast_pos.mp hq) hcop (by simpa only [hc] using happ) A L (Nat.pos_of_ne_zero hz)
  have heval (n : ℕ) : f.eval (n:ℝ) = θ*(n:ℝ)^5 := by simp [f,eval_monomial]
  simp only [heval] at hs
  norm_num only [Nat.cast_ofNat,Int.reduceSub,zpow_neg,zpow_ofNat,Nat.reducePow] at hs
  let B := (q:ℝ)⁻¹+(L:ℝ)⁻¹+(q:ℝ)*(L:ℝ)^(-(5:ℝ))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hL16 : (L:ℝ)^16 ≤ (2*P)^16 := pow_le_pow_left₀ hL.le hLP 16
  have hL15 : (L:ℝ)^15 ≤ (2*P)^15 := pow_le_pow_left₀ hL.le hLP 15
  have hL11 : (L:ℝ)^11 ≤ (2*P)^11 := pow_le_pow_left₀ hL.le hLP 11
  have hfirst : (L:ℝ)^16/(q:ℝ) ≤ 65536*P^15 := by
    apply (div_le_iff₀ hq).mpr
    nlinarith only [hL16,mul_le_mul_of_nonneg_left hqlo (show 0 ≤ 65536*P^15 by positivity)]
  have hthird : (q:ℝ)*(L:ℝ)^11 ≤ 331776*P^15 := by
    apply (mul_le_mul hqhi hL11 (by positivity) (by positivity)).trans_eq
    ring
  have hbnd : (L:ℝ)^16*B ≤ 430080*P^15 := by
    have he : (L:ℝ)^16*B = (L:ℝ)^16/(q:ℝ)+(L:ℝ)^15+(q:ℝ)*(L:ℝ)^11 := by
      dsimp [B]
      rw [Real.rpow_neg hL.le,show (L:ℝ)^(5:ℝ)=(L:ℝ)^5 from Real.rpow_natCast ..]
      field_simp <;> ring
    rw [he]
    nlinarith only [hfirst,hthird,hL15]
  have hscale : ((L:ℝ)^16*B)^(1/16:ℝ) = (L:ℝ)*B^(1/16:ℝ) := by
    rw [Real.mul_rpow (by positivity) hB, ← Real.rpow_natCast (L:ℝ) 16, ← Real.rpow_mul hL.le]
    norm_num
  have hb := Real.rpow_le_rpow (mul_nonneg (by positivity) hB) hbnd (show 0 ≤ (1/16:ℝ) by norm_num)
  rw [hscale,Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_natCast P 15,← Real.rpow_mul hp0.le] at hb
  have hep := Real.rpow_le_rpow hL.le hLP hε.le
  rw [Real.mul_rpow (by norm_num) hp0.le] at hep
  apply hs.trans
  change C*((L:ℝ)^(1+ε))*B^(1/16:ℝ) ≤ _
  rw [Real.rpow_add hL,Real.rpow_one]
  calc _ = C*(L:ℝ)^ε*((L:ℝ)*B^(1/16:ℝ)) := by ring
       _ ≤ C*((2:ℝ)^ε*P^ε)*((430080:ℝ)^(1/16:ℝ)*P^(15*(1/16:ℝ))) :=
         mul_le_mul (mul_le_mul_of_nonneg_left hep hC.le) hb (by positivity) (by positivity)
       _ = (C*(2:ℝ)^ε*(430080:ℝ)^(1/16:ℝ))*(P^ε*P^(15*(1/16:ℝ))) := by ring
       _ = _ := by rw [←Real.rpow_add hp0]; ring_nf

/-- Dirichlet approximation at the scale where the quintic derivative is small on a residue class. -/
theorem dirichlet_quintic {P θ : ℝ} (hP : 1 ≤ P) (hθ : 0 ≤ θ) :
    ∃ a q : ℕ, 0 < q ∧ a.Coprime q ∧ (q:ℝ) ≤ 162*P^4 ∧
      |θ-(a:ℝ)/q| ≤ 1/(q:ℝ)^2 ∧ |θ-(a:ℝ)/q| *P^4*q ≤ 1/160 := by
  let R := ⌈160*P^4⌉₊
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hP1 : 1 ≤ P^4 := one_le_pow₀ hP
  have hRlo : 160*P^4 ≤ (R:ℝ) := Nat.le_ceil _
  have hRhi : (R:ℝ) < 160*P^4+1 := Nat.ceil_lt_add_one (by positivity)
  have hR : 0 < R := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hRlo)
  obtain ⟨r,herr,hd⟩ := Real.exists_rat_abs_sub_le_and_den_le θ hR
  have hq : 0 < (r.den:ℝ) := Nat.cast_pos.mpr r.pos
  have hqR : (r.den:ℝ) ≤ R := by exact_mod_cast hd
  have hval : |(r:ℝ)| = (r.num.natAbs:ℝ)/(r.den:ℝ) := by
    rw [Rat.cast_def,abs_div,abs_of_pos hq,Nat.cast_natAbs,Int.cast_abs]
  have hpos : 0 < ((R:ℝ)+1)*(r.den:ℝ) := by positivity
  have hgap : |θ-(r.num.natAbs:ℝ)/r.den| ≤ 1/(((R:ℝ)+1)*(r.den:ℝ)) := by
    rw [←hval]
    calc abs (θ - abs (r:ℝ)) = abs (abs θ - abs (r:ℝ)) := by rw [abs_of_nonneg hθ]
         _ ≤ |θ-(r:ℝ)| := abs_abs_sub_abs_le_abs_sub ..
         _ ≤ _ := herr
  refine ⟨r.num.natAbs,r.den,r.pos,r.reduced,by linarith only [hqR,hRhi,hP1],hgap.trans ?_,?_⟩
  · apply one_div_le_one_div_of_le (by positivity)
    rw [pow_two]
    gcongr
    linarith only [hqR]
  · have hh := (le_div_iff₀ hpos).mp hgap
    have hscale : 160*P^4 ≤ (R:ℝ)+1 := by linarith
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hscale hq.le)
      (abs_nonneg (θ-(r.num.natAbs:ℝ)/r.den))
    linarith [show |θ-(r.num.natAbs:ℝ)/r.den| *P^4*r.den*160 =
      |θ-(r.num.natAbs:ℝ)/r.den| *((160*P^4)*r.den) by ring]

end
end KawadaWooley.QuinticMonomial
end

section
namespace KawadaWooley.QuinticMonomial
open Finset AnalyticNumberTheory.ExponentialSums
noncomputable section

private theorem positive_residual {A L : ℕ} {P β : ℝ}
    (hP : 0 < P) (hβ : 0 < β) (hA : P ≤ (A:ℝ)+1) (hB : ((A+L:ℕ):ℝ) ≤ 2*P)
    (hsmall : β*P^4 ≤ 1/160) (hL : 0 < L) :
    ‖∑ n ∈ Ioc A (A+L), e (β*(n:ℝ)^5)‖ ≤ 1/(5*β*P^4) := by
  let g := fun x : ℝ => β*x^5
  let l := 5*β*P^4
  have hg : ContDiff ℝ 1 g := by unfold g; fun_prop
  have hd (x : ℝ) : deriv g x = 5*β*x^4 := by
    convert ((hasDerivAt_pow 5 x).const_mul β).deriv using 1 <;> norm_num <;> ring
  have hm : MonotoneOn (deriv g) (Set.Icc ((A+1:ℕ):ℝ) ((A+L:ℕ):ℝ)) := by
    intro u hu v hv huv
    rw [hd,hd]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ((Nat.cast_nonneg _).trans hu.1) huv 4) (by positivity)
  have hl : 0 < l := by dsimp [l]; positivity
  have hl' : l ≤ 1/2 := by dsimp [l]; linarith only [hsmall]
  have hb x (hx : ((A+1:ℕ):ℝ) ≤ x) (hx' : x ≤ ((A+L:ℕ):ℝ)) : l ≤ deriv g x ∧ deriv g x ≤ 1-l := by
    rw [hd]
    have hxP : P ≤ x := hA.trans (by simpa only [Nat.cast_add,Nat.cast_one] using hx)
    have hlower := pow_le_pow_left₀ hP.le hxP 4
    have hupper := pow_le_pow_left₀ (hP.le.trans hxP) (hx'.trans hB) 4
    dsimp only [l]
    constructor
    · exact mul_le_mul_of_nonneg_left hlower (by positivity)
    · nlinarith only [mul_le_mul_of_nonneg_left hupper (show 0 ≤ 5*β by positivity),hsmall]
  have he := KusminLandau.continuous_estimate (A+1) (A+L) (by omega) g hg hm l hl hl' hb
  have hset : Ioc A (A+L) = Icc (A+1) (A+L) := by ext; simp
  rw [hset]
  change ‖∑ n ∈ Icc (A+1) (A+L), Complex.exp (2*Real.pi*Complex.I*(g n:ℂ))‖ ≤ 1/l at he
  have hphase (n : ℕ) : e (β*(n:ℝ)^5) = Complex.exp (2*Real.pi*Complex.I*(g n:ℂ)) := by
    unfold g e
    congr 1
    ring
  simp_rw [hphase]
  exact he

/-- Dyadic first-derivative decay for the zero Fourier coefficient on every subinterval. -/
theorem residual_bound {A L : ℕ} {P β : ℝ}
    (hP : 0 < P) (hA : P ≤ (A:ℝ)+1) (hB : ((A+L:ℕ):ℝ) ≤ 2*P)
    (hsmall : |β| *P^4 ≤ 1/160) :
    ‖∑ n ∈ Ioc A (A+L), e (β*(n:ℝ)^5)‖ ≤ 4*P/(1+|β| *P^5) := by
  have habs := abs_nonneg β
  have hden : 0 < 1+|β| *P^5 := by positivity
  by_cases h : |β| *P^5 ≤ 1
  · have htriv : ‖∑ n ∈ Ioc A (A+L), e (β*(n:ℝ)^5)‖ ≤ (L:ℝ) := by
      apply (norm_sum_le ..).trans
      simp
    apply htriv.trans
    apply (le_div_iff₀ hden).mpr
    have hl : (L:ℝ) ≤ 2*P := by
      push_cast at hB
      linarith only [hB,(Nat.cast_nonneg A : 0 ≤ (A : ℝ))]
    nlinarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg L),hl]
  by_cases hl : L=0
  · subst L; simpa using (show 0 ≤ 4*P/(1+|β| *P^5) by positivity)
  have hβ : 0 < |β| := by
    by_contra! he
    have := le_antisymm he habs
    rw [this,zero_mul] at h
    norm_num at h
  have he := positive_residual hP hβ hA hB hsmall (Nat.pos_of_ne_zero hl)
  have hn : ‖∑ n ∈ Ioc A (A+L), e (β*(n:ℝ)^5)‖ = ‖∑ n ∈ Ioc A (A+L), e (|β| *(n:ℝ)^5)‖ := by
    rcases le_total 0 β with hp|hn
    · rw [abs_of_nonneg hp]
    · rw [abs_of_nonpos hn]
      simp_rw [neg_mul,←star_e,←star_sum,norm_star]
  rw [hn]
  apply he.trans
  apply (div_le_div_iff₀ (by positivity) hden).mpr
  nlinarith only [lt_of_not_ge h]

/-- A reduced rational approximation for the dyadic integer quintic sum. -/
theorem major_estimate {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (a A L : ℕ) (P β : ℝ),
      a.Coprime q → 0 < P → P ≤ (A:ℝ)+1 → ((A+L:ℕ):ℝ) ≤ 2*P →
      |β| *P^4*q ≤ 1/160 →
      ‖∑ n ∈ Ioc A (A+L), e (((a:ℝ)/q+β)*(n:ℝ)^5)‖ ≤
        20*KawadaWooley.QuinticWeight.w5 q*P/(1+|β| *P^5) + C*(q:ℝ)^(15/16+ε) := by
  obtain ⟨C,hC,herr⟩ := local_power_error hε
  refine ⟨C,hC,?_⟩
  intro q _ a A L P β hcop hP hA hB hsmall
  have he := herr a A L P β hcop hP hB hsmall
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hs : |β| *P^4 ≤ 1/160 :=
    (le_mul_of_one_le_right (by positivity) hq1).trans hsmall
  have hr := residual_bound hP hA hB hs
  have hc := KawadaWooley.QuinticWeight.complete_sum_bound q a (NeZero.pos q) hcop
  have hw := KawadaWooley.QuinticWeight.w5_nonneg q
  have hzero : ‖(q:ℂ)⁻¹ * completeExpSum q a 5 * (∑ n ∈ Ioc A (A+L), e (β*(n:ℝ)^5))‖ ≤
        20*KawadaWooley.QuinticWeight.w5 q*P/(1+|β| *P^5) := by
    rw [norm_mul,norm_mul,show ‖(q:ℂ)⁻¹‖=(q:ℝ)⁻¹ by simp]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity)) hr (norm_nonneg _) (by positivity)).trans_eq
    field_simp
    ring
  exact (norm_le_insert' _ _).trans (add_le_add hzero he)

open KawadaWooley.QuinticWeight

private theorem overall_constants {D E b : ℝ} (hD : 0<D) (hE : 0<E) (hb : 1≤b) :
    let C := D+2*E+40*b
    D ≤ C ∧ 20*b+E ≤ C ∧ 2*E ≤ C ∧ 40 ≤ C := by
  dsimp only
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

private theorem outer_envelope {S M E b K F : ℝ} (hF : 0 ≤ F)
    (hs : S ≤ 20*M+E*F) (hm : M≤b*F) (hK : 20*b+E≤K) : S≤K*F := by
  nlinarith only [hs,hm,mul_le_mul_of_nonneg_right hK hF]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000 in
/-- A long integer quintic sum forces a small denominator with the sharp quintic arc weight. -/
theorem quintic_dichotomy {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P θ : ℝ} {A L : ℕ},
      1 ≤ P → 0 ≤ θ → P ≤ (A:ℝ)+1 → ((A+L:ℕ):ℝ) ≤ 2*P →
      let S := ‖∑ n ∈ Ioc A (A+L), e (θ*(n:ℝ)^5)‖
      S ≤ C*P^(15/16+ε) ∨ ∃ a q : ℕ, 0 < q ∧ a.Coprime q ∧
        (q:ℝ)*(1+|θ-(a:ℝ)/q| *P^5) < P^(5/16:ℝ) ∧
        S ≤ C*w5 q*P/(1+|θ-(a:ℝ)/q| *P^5) := by
  obtain ⟨D,hD,hlarge⟩ := large_denominator hε
  obtain ⟨E,hE,hmajor⟩ := major_estimate hε
  let C : ℝ := D+2*E+40*5^3125
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro P θ A L hP hθ hA hB
  let S := ‖∑ n ∈ Ioc A (A+L), e (θ*(n:ℝ)^5)‖
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hex : 0 ≤ (15/16:ℝ)+ε := by positivity
  have hp := Real.rpow_pos_of_pos hP0 (15/16+ε)
  obtain ⟨hDle,hfarC,hEC,hconst⟩ := overall_constants hD hE
    (one_le_pow₀ (by norm_num : (1:ℝ)≤5) (n:=3125))
  obtain ⟨a,q,hq,hcop,hqhi,happ,hscale⟩ := dirichlet_quintic hP hθ
  haveI : NeZero q := ⟨hq.ne'⟩
  by_cases hqlo : P ≤ (q:ℝ)
  · left
    have hL : (L:ℝ) ≤ 2*P := by push_cast at hB; linarith only [hB,(Nat.cast_nonneg A : 0 ≤ (A:ℝ))]
    have h := hlarge (a:ℤ) hP hqlo hqhi hL (by simpa using hcop) (by simpa using happ) (A := A)
    exact h.trans (mul_le_mul_of_nonneg_right hDle hp.le)
  let β := θ-(a:ℝ)/q
  let t := |β| *P^5
  have ht : 0 ≤ t := by dsimp [t]; positivity
  let M := w5 q*P/(1+t)
  have hM : 0 ≤ M := div_nonneg (mul_nonneg (w5_nonneg q) hP0.le) (by linarith)
  have hfull := hmajor a A L P β hcop hP0 hA hB hscale
  rw [show (a:ℝ)/q + β = θ by dsimp [β]; ring] at hfull
  have hs : S ≤ 20*M + E*P^(15/16+ε) := by
    calc S ≤ 20*w5 q*P/(1+t) + E*(q:ℝ)^(15/16+ε) := hfull
         _ ≤ 20*w5 q*P/(1+t) + E*P^(15/16+ε) := by gcongr; exact le_of_not_ge hqlo
         _ = _ := by dsimp [M]; ring
  by_cases hfar : P^(5/16:ℝ) ≤ (q:ℝ)*(1+t)
  · left
    have hv := QuinticPruning.height_decay (η:=0) (ν:=1/5) (Real.rpow_pos_of_pos hP0 _) ht hq
      (by norm_num) (by norm_num) (by norm_num) hfar
    simp only [Real.rpow_zero,one_mul] at hv
    have hdecay : M ≤ 5^3125*P^(15/16:ℝ) := by
      have h' := mul_le_mul_of_nonneg_right hv hP0.le
      rw [← Real.rpow_mul hP0.le] at h'
      calc M = w5 q/(1+t)*P := by dsimp [M]; ring
           _ ≤ _ := h'.trans_eq (by
             rw [show (15/16:ℝ)=(5/16)*(-(1/5))+1 by norm_num,Real.rpow_add hP0,Real.rpow_one]
             ring)
    have hpow : P^(15/16:ℝ) ≤ P^(15/16+ε) := Real.rpow_le_rpow_of_exponent_le hP (by linarith)
    have hstep := hdecay.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
    exact outer_envelope hp.le hs hstep hfarC
  by_cases hsmall : S ≤ C*P^(15/16+ε)
  · exact Or.inl hsmall
  right
  refine ⟨a,q,hq,hcop,lt_of_not_ge hfar,?_⟩
  have hrem := (mul_le_mul_of_nonneg_right hEC hp.le).trans (le_of_lt (lt_of_not_ge hsmall))
  have hmain : S ≤ 40*M := by linarith only [hs,hrem]
  calc _ ≤ 40*M := hmain
       _ ≤ C*M := mul_le_mul_of_nonneg_right hconst hM
       _ = _ := by dsimp [M,t,β]; ring

end
end KawadaWooley.QuinticMonomial
end
