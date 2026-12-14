import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchEOne
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.ExceptionalModuli
import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchDispMoments
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedRows
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedBox
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedScale
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

open TwinSwitch.Disp

section PartDispMainLow

open Filter Finset TwinSwitch.RChenDisp
open scoped Classical

namespace ChenTriangle

private theorem divisors_card_mono {m n : ℕ} (hn : n ≠ 0) (h : m ∣ n) :
    m.divisors.card ≤ n.divisors.card :=
  card_le_card (Nat.divisors_subset_of_dvd hn h)

theorem norm_linked_divisor_majorant (X B : ℕ) (P Q R : Finset ℕ)
    (a : ℕ → ℂ) (b : ℕ → ℕ → ℂ) (f : ℕ → ℂ) (E : ℝ)
    (hX : 1 ≤ X) (hD : ∀ p ∈ P, ∀ q ∈ Q, ∀ r ∈ R, p*q*r ∈ Icc 1 X) (hE : 0 ≤ E)
    (ha : ∀ n, ‖a n‖ ≤ (n.divisors.card : ℝ)^B)
    (hb : ∀ v w, ‖b v w‖ ≤ ((v*w).divisors.card : ℝ)^B)
    (hf : ∀ p ∈ P, ∀ q ∈ Q, ∀ r ∈ R, a p*b q r ≠ 0 → ‖f (p*q*r)‖ ≤ E/((p*q*r).totient : ℝ)) :
    ‖∑ u ∈ P, ∑ v ∈ Q, ∑ w ∈ R,
      a u * b v w * f (u*v*w)‖ ≤
      E * (2 * (1 + Real.log (X : ℝ))^(2^(2*B+2)+1 : ℕ)) := by
  let T := P ×ˢ (Q ×ˢ R)
  let prod (p : ℕ × ℕ × ℕ) := p.1*p.2.1*p.2.2
  have hmap (p : ℕ × ℕ × ℕ) (hp : p ∈ T) : prod p ∈ Icc 1 X := by
    obtain ⟨hu, hvw⟩ := mem_product.mp hp
    obtain ⟨hv, hw⟩ := mem_product.mp hvw
    exact hD _ hu _ hv _ hw
  have hcard (d : ℕ) (hd : d ∈ Icc 1 X) :
      (T.filter (fun p => prod p = d)).card ≤ d.divisors.card^2 := by
    have hd0 := Nat.ne_of_gt (mem_Icc.mp hd).1
    rw [pow_two, ← card_product]
    apply card_le_card_of_injOn (fun p : ℕ × ℕ × ℕ => (p.1, p.2.1))
    · intro p hp
      have h := (mem_filter.mp hp).2
      change (p.1,p.2.1) ∈ d.divisors ×ˢ d.divisors
      simp only [mem_product, Nat.mem_divisors]
      exact ⟨⟨⟨p.2.1*p.2.2, by rw [← h]; simp [prod, mul_assoc]⟩, hd0⟩,
        ⟨⟨p.1*p.2.2, by rw [← h]; simp [prod, mul_left_comm, mul_assoc]⟩, hd0⟩⟩
    · rintro ⟨u,v,w⟩ hp ⟨u',v',w'⟩ hp' h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      have he : u*v*w = u*v*w' :=
        (mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm
      have hpos : 0 < u*v := by
        have hdp : 0 < u*v*w := (mem_Icc.mp (hmap (u,v,w) (mem_filter.mp hp).1)).1
        exact Nat.pos_of_ne_zero (fun hz => by simp [hz] at hdp)
      have hw := Nat.eq_of_mul_eq_mul_left hpos he
      rw [hw]
  have hpt (p : ℕ × ℕ × ℕ) (hp : p ∈ T) :
      ‖a p.1 * b p.2.1 p.2.2 * f (prod p)‖ ≤
        E * ((prod p).divisors.card : ℝ)^(2*B)/(prod p).totient := by
    have hd := hmap p hp
    have hd0 := Nat.ne_of_gt (mem_Icc.mp hd).1
    have hu : p.1 ∣ prod p := ⟨p.2.1*p.2.2, by simp [prod, mul_assoc]⟩
    have hvw : p.2.1*p.2.2 ∣ prod p := ⟨p.1, by dsimp [prod]; ring⟩
    have ha' : ‖a p.1‖ ≤ ((prod p).divisors.card : ℝ)^B :=
      (ha _).trans (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast divisors_card_mono hd0 hu) _)
    have hb' : ‖b p.2.1 p.2.2‖ ≤ ((prod p).divisors.card : ℝ)^B :=
      (hb _ _).trans (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast divisors_card_mono hd0 hvw) _)
    by_cases hz : a p.1 * b p.2.1 p.2.2 = 0
    · rw [hz, zero_mul, norm_zero]
      positivity
    obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
    obtain ⟨hp₃,hp₄⟩ := mem_product.mp hp₂
    rw [norm_mul, norm_mul]
    calc
      _ ≤ ((prod p).divisors.card : ℝ)^B * ((prod p).divisors.card : ℝ)^B *
          (E/(prod p).totient) := by gcongr; exact hf _ hp₁ _ hp₃ _ hp₄ hz
      _ = _ := by rw [two_mul, pow_add]; ring
  have hprod :
      (∑ u ∈ P, ∑ v ∈ Q, ∑ w ∈ R,
        a u * b v w * f (u*v*w)) = ∑ p ∈ T, a p.1*b p.2.1 p.2.2*f (prod p) := by
    simp only [T, prod, sum_product]
  rw [hprod]
  calc
    _ ≤ ∑ p ∈ T, E * ((prod p).divisors.card : ℝ)^(2*B)/(prod p).totient :=
      (norm_sum_le _ _).trans (sum_le_sum hpt)
    _ = ∑ d ∈ Icc 1 X, ∑ _p ∈ T.filter (fun p => prod p = d),
        E*(d.divisors.card : ℝ)^(2*B)/d.totient := by
      rw [← sum_fiberwise_of_maps_to hmap]
      exact sum_congr rfl fun d _ => sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
    _ ≤ ∑ d ∈ Icc 1 X, E*((d.divisors.card : ℝ)^(2*B+2)/d.totient) := by
      apply sum_le_sum
      intro d hd
      rw [sum_const, nsmul_eq_mul]
      calc
        _ ≤ ((d.divisors.card : ℝ)^2) * (E*(d.divisors.card : ℝ)^(2*B)/d.totient) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard d hd) (by positivity)
        _ = _ := by rw [pow_add]; ring
    _ = E * (∑ d ∈ Icc 1 X, (d.divisors.card : ℝ)^(2*B+2)/d.totient) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (ExceptionalModuli.sum_divisors_pow_div_totient_le _ _ hX) hE

/-- Short-prime Siegel–Walfisz summed over three modulus columns with
divisor-bounded weights. Only actual nonzero coefficients need coprimality. -/
theorem eventually_linked_lowRect (A B C : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {P Q R J : Finset ℕ} {D N V L : ℕ} {a : ℕ → ℂ} {b : ℕ → ℕ → ℂ},
        1 ≤ D → (D:ℝ) ≤ x → x^(1/4:ℝ) ≤ N → N ≤ V → V ≤ 2*N →
        (J.card:ℝ)*V ≤ 8*x → (L:ℝ) ≤ (Real.log x)^C →
        (∀ p ∈ P, ∀ q ∈ Q, ∀ r ∈ R, p*q*r ∈ Icc 1 D) →
        (∀ n, ‖a n‖ ≤ (n.divisors.card:ℝ)^B) →
        (∀ v w, ‖b v w‖ ≤ ((v*w).divisors.card:ℝ)^B) →
        (∀ p ∈ P, ∀ q ∈ Q, ∀ r ∈ R, a p*b q r ≠ 0 →
          ∀ n ∈ (Ioc N V).filter Nat.Prime, Nat.Coprime n (p*q*r)) →
        ‖∑ p ∈ P, ∑ q ∈ Q, ∑ r ∈ R,
          a p*b q r*lowRect ((Ioc N V).filter Nat.Prime) J (p*q*r) L‖ ≤
          K*x/(Real.log x)^A := by
  let Z := 2^(2*B+2)+1
  let U := A+2*C+Z
  have hU : 0 < (U:ℝ) := by dsimp [U]; positivity
  obtain ⟨k,hk,N₀,hN₀,hchar⟩ :=
    norm_lowRect_short_sw (U:ℝ) ((2*C+2:ℕ):ℝ) hU (by positivity)
  let k' := k*4^U+1
  have hk' : 0 < k' := by dsimp [k']; positivity
  refine ⟨16*k'*2^Z,by positivity,?_⟩
  have hpre := (isLittleO_log_rpow_rpow_atTop (U:ℝ) (by norm_num : (0:ℝ) < 1/4)).def
    (show 0 < (1:ℝ) by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℝ), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (16:ℝ)),
    (tendsto_rpow_atTop (by norm_num : 0 < (1/4:ℝ))).eventually
      (eventually_ge_atTop (N₀:ℝ)),hpre]
    with x hx hlog hxN hpow
  intro P Q R J D N V L a b hD hDx hN hNV hV hJV hL hprod ha hb hcop
  have hx0 := zero_lt_one.trans_le hx
  have hlogx : 16 ≤ Real.log x := hlog
  have hlog0 : 0 < Real.log x := by linarith
  have hVlo : x^(1/4:ℝ) ≤ (V:ℝ) := hN.trans (Nat.cast_le.mpr hNV)
  have hlogUV : Real.log x ≤ 4*Real.log (V:ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hVlo
    rw [Real.log_rpow hx0] at h
    linarith only [h]
  have hlogV : 4 ≤ Real.log (V:ℝ) := by linarith only [hlogUV,hlogx]
  have hlogV0 : 0 < Real.log (V:ℝ) := by linarith
  have hN' : N₀ ≤ N := Nat.cast_le.mp (hxN.trans hN)
  have hLsw : (L:ℝ) ≤ (Real.log (V:ℝ))^((2*C+2:ℕ):ℝ) := by
    rw [Real.rpow_natCast]
    calc
      _ ≤ (Real.log x)^C := hL
      _ ≤ ((Real.log (V:ℝ))^2)^C := by
        apply pow_le_pow_left₀ hlog0.le
        nlinarith only [hlogUV,hlogV,mul_nonneg (sub_nonneg.mpr hlogV) hlogV0.le]
      _ = (Real.log (V:ℝ))^(2*C) := by rw [pow_mul]
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  have hpV : (Real.log x)^U ≤ (V:ℝ) := by
    rw [← Real.rpow_natCast]
    refine le_trans ?_ hVlo
    simpa only [one_mul,Real.norm_of_nonneg (Real.rpow_nonneg hlog0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] using hpow
  have hratio : k*(V:ℝ)/(Real.log (V:ℝ))^(U:ℝ)+1 ≤ k'*(V:ℝ)/(Real.log x)^U := by
    rw [Real.rpow_natCast]
    have hdp : (Real.log x)^U ≤ 4^U*(Real.log (V:ℝ))^U :=
      (pow_le_pow_left₀ hlog0.le hlogUV _).trans_eq (mul_pow _ _ _)
    have h₁ : k*(V:ℝ)/(Real.log (V:ℝ))^U ≤ (k*4^U)*(V:ℝ)/(Real.log x)^U := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      calc
        _ ≤ (k*(V:ℝ))*(4^U*(Real.log (V:ℝ))^U) :=
          mul_le_mul_of_nonneg_left hdp (by positivity)
        _ = _ := by ring
    have h₂ : (1:ℝ) ≤ (V:ℝ)/(Real.log x)^U := (one_le_div (by positivity)).mpr hpV
    calc
      _ ≤ (k*4^U)*(V:ℝ)/(Real.log x)^U+(V:ℝ)/(Real.log x)^U := add_le_add h₁ h₂
      _ = _ := by dsimp [k']; ring
  let E := (J.card:ℝ)*(L:ℝ)^2*(k'*(V:ℝ)/(Real.log x)^U)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hpt (p : ℕ) (hp : p ∈ P) (q : ℕ) (hq : q ∈ Q) (r : ℕ) (hr : r ∈ R)
      (hne : a p*b q r ≠ 0) :
      ‖lowRect ((Ioc N V).filter Nat.Prime) J (p*q*r) L‖ ≤ E/((p*q*r).totient:ℝ) := by
    have hd := (mem_Icc.mp (hprod p hp q hq r hr)).1
    refine (hchar N V (p*q*r) L J hN' hNV hV hd hLsw (hcop p hp q hq r hr hne)).trans ?_
    dsimp [E]
    gcongr
  have hlogD := Real.log_nonneg (by exact_mod_cast hD : 1 ≤ (D:ℝ))
  have hlogDx := Real.log_le_log (by exact_mod_cast hD : 0 < (D:ℝ)) hDx
  have hu : 1+Real.log (D:ℝ) ≤ 2*Real.log x := by linarith
  refine (norm_linked_divisor_majorant D B P Q R a b
    (fun d => lowRect ((Ioc N V).filter Nat.Prime) J d L) E hD hprod hE ha hb hpt).trans ?_
  calc
    _ ≤ E*(2*(2*Real.log x)^Z) := by unfold Z; gcongr
    _ = 2*k'*2^Z*((J.card:ℝ)*V)*(L:ℝ)^2*(Real.log x)^Z/(Real.log x)^U := by
      dsimp [E]
      rw [mul_pow]
      ring
    _ ≤ 2*k'*2^Z*(8*x)*((Real.log x)^C)^2*(Real.log x)^Z/(Real.log x)^U := by gcongr
    _ = _ := by
      dsimp [U]
      rw [pow_add, pow_add, Nat.mul_comm 2 C, pow_mul]
      field_simp
      ring

end ChenTriangle

end PartDispMainLow

section PartDispMomentsPower

open Finset TwinSwitch TwinSwitch.RChenDisp SwitchSqrt
open scoped Classical ComplexConjugate

namespace ChenTriangle

private lemma s2_scaled_tail {x Y M Q D A : ℝ} {P : ℕ}
    (hQ : 0 < Q) (hQM : Q ≤ M) (hD' : 16*D^2 ≤ x)
    (hA : 0 ≤ A) (hAY : A ≤ 12/Y) :
    D * (12*Q*D/M * A^P) ≤ M/Q * (x * (12/Y)^P) := by
  have hm := hQ.trans_le hQM
  have h₁ : Q/M ≤ 1 := (div_le_one hm).mpr hQM
  have h₂ : 1 ≤ M/Q := (one_le_div hQ).mpr hQM
  have hx : 0 ≤ x := le_trans (by positivity) hD'
  calc
    _ = 12*D^2 * (Q/M) * A^P := by ring
    _ ≤ 12*D^2 * 1 * (12/Y)^P := by gcongr
    _ ≤ 1 * (x * (12/Y)^P) := by
      rw [mul_one,one_mul]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hD',sq_nonneg D])
        (pow_nonneg (hA.trans hAY) _)
    _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (mul_nonneg hx (pow_nonneg (hA.trans hAY) _))

private lemma s2_uniform_totient {q s : ℕ} {x : ℝ}
    (hq : 1 ≤ q) (hs : 1 ≤ s) (hq' : (q:ℝ) ≤ x) (hs' : (s:ℝ) ≤ x) :
    (q:ℝ)*s / ((q*s).totient:ℝ) ≤ 2 * (2*(1+Real.log x)) := by
  have h₁ : (0:ℝ) < q := by exact_mod_cast hq
  have h₂ : (0:ℝ) < s := by exact_mod_cast hs
  rw [← Nat.cast_mul]
  refine (div_totient_le_two_log_add_one (q*s) (Nat.mul_pos hq hs)).trans ?_
  rw [Nat.cast_mul,Real.log_mul h₁.ne' h₂.ne']
  linarith [Real.log_le_log h₁ hq',Real.log_le_log h₂ hs']

/-- Mixed dispersion at the common scale. The factor in front of the Poisson
tail is at most x because Q ≤ M and 16(RS)² ≤ x. -/
theorem mixedTwo_normalized (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x Y B : ℝ} {M N Q R S L W K : ℕ}
      {I T : Finset ℕ} {β : ℕ → ℂ},
      MomentBounds x Y M N Q R S → L < W → 1 ≤ K →
      (∀ i ∈ I, i.Prime ∧ N < i ∧ i ≤ 2*N) → T ⊆ bulkT R S →
      (∀ i ∈ I, ∀ t ∈ T, Nat.Coprime i t) →
      (∀ t ∈ T, ∀ p : ℕ, p.Prime → p ∣ t → W ≤ p) →
      (∀ n ≤ 6*M*N, n.divisors.card ≤ K) → 0 ≤ B → (∀ t ∈ T, ‖β t‖ ≤ B) →
      ‖mixedTwo I T β Q M L - (fixedZero2 I T β Q M L +
        (M:ℂ)*firstFrequency I T β Q M (truncationOne Y M Q R S) L 0)‖ ≤
        (M:ℝ)*(N:ℝ)^2/Q * C * B^2 * (2*(1+Real.log x)) * (L:ℝ)^2 *
          ((K:ℝ)^3/W + x*(12/Y)^P) := by
  obtain ⟨C,hC,h⟩ := mixedTwo_bound_coprime P
  refine ⟨2*C,by positivity,?_⟩
  intro x Y B M N Q R S L W K I T β sc hW hK hi hT hc hr hτ hB hβ
  have g := sc.support hW hi hT hc hr
  have hdiv (n : ℕ) (hn : n ≤ max (3*M*(2*N)) (12*Q*(R*S))) : n.divisors.card ≤ K := by
    apply hτ n
    refine hn.trans (max_le (by ring_nf; exact le_rfl) ?_)
    calc
      _ = 3*Q * (4*(R*S)) := by ring
      _ ≤ N*M := Nat.mul_le_mul sc.hq_lt.le sc.hTM
      _ = M*N := Nat.mul_comm _ _
      _ ≤ _ := Nat.mul_le_mul_right N (by omega)
  have hx : 1 ≤ x := (show 1 ≤ (N:ℝ) by exact_mod_cast (show 1 ≤ N by have := sc.hn; omega)).trans sc.hnhi
  have hlog := Real.log_nonneg hx
  have hφ (q : ℕ) (hq : q ∈ RChenETwo.qWindow Q) (s : ℕ) (hs : s ∈ T) :
      (q:ℝ)*s / ((q*s).totient:ℝ) ≤ 2*(2*(1+Real.log x)) := by
    exact s2_uniform_totient (S2Good.mod_pos hq) (g.sec_pos hs)
      ((Nat.cast_le.mpr ((mem_Icc.mp (mem_filter.mp hq).1).2.trans sc.hq_lt.le)).trans sc.hnhi)
      ((Nat.cast_le.mpr (mem_Icc.mp (g.secondary s hs).1).2).trans sc.tbound)
  have hcard : (I.card:ℝ) ≤ N := by
    have hi' : I ⊆ Ioc N (2*N) := fun i h => mem_Ioc.mpr (hi i h).2
    exact_mod_cast (card_le_card hi').trans
      (show (Ioc N (2*N)).card ≤ N by rw [Nat.card_Ioc]; omega)
  have htail : ((R*S:ℕ):ℝ) * s2Remainder P Q (R*S) M (truncationOne Y M Q R S) ≤
      (M:ℝ)/Q * (x * (12/Y)^P) := by
    exact s2_scaled_tail (by exact_mod_cast sc.hq)
      (Nat.cast_le.mpr (sc.hqn.trans sc.hNM)) sc.hthi (by positivity) sc.poissonOne
  refine (h g β M (2*N) (truncationOne Y M Q R S) K B (2*(2*(1+Real.log x)))
    sc.hm hK hB (by positivity) (fun i h => (hi i h).2.2) hβ hdiv hφ).trans ?_
  calc
    _ ≤ C*B^2*(2*(2*(1+Real.log x)))*(N:ℝ)^2*(L:ℝ)^2*
        ((M:ℝ)/Q*(K:ℝ)^3/W + (M:ℝ)/Q*(x*(12/Y)^P)) := by
      have hn : 0 ≤ s2Remainder P Q (R*S) M (truncationOne Y M Q R S) := by
        unfold s2Remainder
        positivity
      gcongr
    _ = _ := by ring

private lemma s2_residual_power {P : ℕ} {A C K x W Y J L D : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hK : 1 ≤ K) (hx : 1 ≤ x) (hW : 0 ≤ W)
    (hY : 1 ≤ Y) (hJ : 1 ≤ J)
    (hr : K^10/W ≤ D) (hp : x^10*K^10*(48/Y)^P ≤ D) :
    K^2 * (A*C*(K^2)^2*(2*J)*L^2*(K^3/W + x*(12/Y)^P)) ≤
      A*(4*C)*(J^4*L^2)*D := by
  have hr' : K^9/W ≤ D :=
    (div_le_div_of_nonneg_right (pow_le_pow_right₀ hK (by norm_num)) hW).trans hr
  have hp' : x*K^6*(12/Y)^P ≤ D := by
    refine le_trans ?_ hp
    have hx' : x ≤ x^10 := (pow_one x).symm.le.trans (pow_le_pow_right₀ hx (by norm_num))
    gcongr <;> norm_num
  have hj : J ≤ J^4 := (pow_one J).symm.le.trans (pow_le_pow_right₀ hJ (by norm_num))
  calc
    _ = A*(2*C)*(J*L^2)*(K^9/W + x*K^6*(12/Y)^P) := by ring
    _ ≤ A*(2*C)*(J^4*L^2)*(D+D) := by gcongr
    _ = _ := by ring

/-- The mixed term with its first frequency included in the power saving.
The two outer powers of the divisor cap pay for the first Cauchy estimate. -/
theorem mixedTwo_power (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x margin u : ℝ} {M N Q R S L : ℕ}
      {I T : Finset ℕ} {β : ℕ → ℂ},
      MomentBounds x (dispY x margin) M N Q R S → PowerBudget x margin u P →
      margin ≤ 1 → ((R*S:ℕ):ℝ)*Real.sqrt (N:ℝ)/M ≤ 3*x^(-(1/20:ℝ)) → L < dispW x u →
      (∀ i ∈ I, i.Prime ∧ N < i ∧ i ≤ 2*N) → T ⊆ bulkT R S →
      (∀ i ∈ I, ∀ t ∈ T, Nat.Coprime i t) →
      (∀ t ∈ T, ∀ p : ℕ, p.Prime → p ∣ t → dispW x u ≤ p) →
      (∀ n ≤ 6*M*N, n.divisors.card ≤ dispK x margin u) →
      (∀ t ∈ T, ‖β t‖ ≤ (dispK x margin u:ℝ)^2) →
      (dispK x margin u:ℝ)^2 * ‖mixedTwo I T β Q M L - fixedZero2 I T β Q M L‖ ≤
        (M:ℝ)*(N:ℝ)^2/Q*C*(1+Real.log x)^4*(L:ℝ)^2*x^(-dispDelta margin u) := by
  obtain ⟨C,hC,h₂⟩ := ChenTriangle.mixedTwo_normalized P
  obtain ⟨E,hE,h₁⟩ := ChenTriangle.firstFrequency_power P
  refine ⟨4*C+E,by positivity,?_⟩
  intro x margin u M N Q R S L I T β sc pb hm hn hW hi hT hc hr hτ hβ
  let K := (dispK x margin u:ℝ)
  let Y := dispY x margin
  let A := (M:ℝ)*(N:ℝ)^2/Q
  let J := (1+Real.log x)^4*(L:ℝ)^2
  let D := x^(-dispDelta margin u)
  let F := (M:ℂ)*firstFrequency I T β Q M (truncationOne Y M Q R S) L 0
  have hK : 1 ≤ K := by unfold K; exact_mod_cast pb.k_ge
  have hA : 0 ≤ A := by unfold A; positivity
  have hJ : 0 ≤ J := by unfold J; positivity
  have hx := pb.x_ge
  have hlog := Real.log_nonneg hx
  have hL : 1 ≤ 1+Real.log x := le_add_of_nonneg_right hlog
  have hR : K^2 * ‖mixedTwo I T β Q M L - (fixedZero2 I T β Q M L + F)‖ ≤
      A*(4*C)*J*D := by
    have hh := h₂ sc hW pb.k_ge hi hT hc hr hτ (by positivity) hβ
    exact (mul_le_mul_of_nonneg_left hh (sq_nonneg K)).trans
      (s2_residual_power hA hC.le hK hx (Nat.cast_nonneg _) pb.y_ge hL pb.rough pb.poisson)
  have hF : K^2 * ‖F‖ ≤ A*E*J*D := by
    have hh := h₁ (L := L) pb hm sc.hm sc.hn sc.hq sc.hr sc.hs sc.hnhi sc.tbound sc.hq_lt
      sc.hOne_lt hn (fun i h => mem_filter.mpr ⟨mem_Ioc.mpr (hi i h).2,(hi i h).1⟩)
      (fun _ h => (mem_filter.mp (hT h)).1) (fun i h t ht => (hc i h t ht).symm) hβ
    refine hh.trans (le_of_eq ?_)
    unfold A J D
    ring
  have he : mixedTwo I T β Q M L - fixedZero2 I T β Q M L =
      mixedTwo I T β Q M L - (fixedZero2 I T β Q M L + F) + F := by ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg K)).trans ?_
  rw [mul_add]
  refine (add_le_add hR hF).trans (le_of_eq ?_)
  unfold A J D
  ring

end ChenTriangle

end PartDispMomentsPower

section PartDispMainBox

open Finset Filter TwinSwitch TwinSwitch.RChenDisp TwinSwitch.RChenETwo
open scoped Classical

namespace ChenTriangle

noncomputable section

/-- The third moment input at a single fixed box. Further geometric
conditions can be imposed where this input is established. -/
def ThirdAt (P : ℕ) (x margin u C : ℝ) (M N Q R S : ℕ)
    (I : Finset ℕ) (w : ℕ → ℕ → ℂ) : Prop :=
  ∀ {q t : ℝ} {T : Finset ℕ},
      MomentBounds x (dispY x margin) M N Q R S → PowerBudget x margin u P →
      q+margin ≤ t → x^t/2 ≤ (N:ℝ) → (Q:ℝ) ≤ 2*x^q → 3 ≤ N →
      (∀ i ∈ I, i.Prime ∧ N < i ∧ i ≤ 2*N) →
      T ⊆ bulkT R S → (∀ i ∈ I, ∀ b ∈ T, Nat.Coprime i b) → (∀ b ∈ bulkT R S, b ∉ T → splitWeight R S w b = 0) →
      (∀ b ∈ T, ∀ p : ℕ, p.Prime → p ∣ b → dispW x u ≤ p) →
      (∀ b ∈ bulkT R S, b.divisors.card ≤ dispK x margin u) →
      (∀ a ∈ Icc 1 (3*M), ∀ i ∈ I, (a*i-2).divisors.card ≤ dispK x margin u) →
      (∀ r ∈ Icc R (2*R), ∀ s ∈ Icc S (2*S), ‖w r s‖ ≤ dispK x margin u) →
      (dispK x margin u:ℝ)^2 *
        ‖smoothThree I (splitWeight R S w) M Q R S - zero3full I (splitWeight R S w) M Q R S‖ ≤
        (M:ℝ)*(N:ℝ)^2/Q*C*x^(-dispDelta margin u)

lemma MomentBounds.q_log {x Y : ℝ} {M N Q R S : ℕ}
    (sc : MomentBounds x Y M N Q R S) (hl : 1 ≤ Real.log x) :
    1 + Real.log (2*(Q:ℝ)) ≤ 3*Real.log x := by
  have hQ := sc.hq
  have hq : 2*(Q:ℝ) ≤ x :=
    (show 2*(Q:ℝ) ≤ N by exact_mod_cast (show 2*Q ≤ N by have := sc.hq_lt; omega)).trans
      sc.hnhi
  linarith only [hl,Real.log_le_log (by positivity) hq]

private lemma on_nat {p : ℝ → Prop} (h : ∀ᶠ x : ℝ in atTop, p x) :
    ∀ᶠ X : ℕ in atTop, p (X : ℝ) :=
  tendsto_natCast_atTop_atTop.eventually h


/-- Uniform high-conductor estimate with a free long subset.
Only nonzero secondary weights have support conditions. -/
theorem dyadic_high (A B P : ℕ) {margin u C₃ : ℝ}
    (hm₀ : 1/10^8 ≤ margin) (hm₁ : margin ≤ 1) (hu : 0 < u)
    (hP' : 20 ≤ (P:ℝ)*margin/100) (hC₃ : 0 < C₃) :
    ∀ᶠ X : ℕ in atTop,
    ∀ {t q : ℝ} {N M Q R S : ℕ} {I J : Finset ℕ} {a : ℕ → ℂ} {w : ℕ → ℕ → ℂ},
      MomentBounds X (dispY X margin) M N Q R S →
      q+margin ≤ t → (X:ℝ)^t/2 ≤ N → (Q:ℝ) ≤ 2*(X:ℝ)^q →
      (N:ℝ)*M ≤ 2*(X:ℝ) →
      ((R*S:ℕ):ℝ)*Real.sqrt (N:ℝ)/M ≤ 3*(X:ℝ)^(-(1/20:ℝ)) →
      (∀ i ∈ I, i.Prime ∧ N < i ∧ i ≤ 2*N) → J ⊆ Icc M (2*M) →
      (∀ n, ‖a n‖ ≤ (n.divisors.card:ℝ)^B) →
      (∀ n, ¬ Odd n → a n = 0) →
      (∀ v w', ‖w v w'‖ ≤ ((v*w').divisors.card:ℝ)^B) →
      (∀ v w', ¬ Odd (v*w') → w v w' = 0) →
      (∀ v ∈ Icc R (2*R), ∀ w' ∈ Icc S (2*S), w v w' ≠ 0 →
        ∀ p : ℕ, p.Prime → p ∣ v*w' → (X:ℝ)^u ≤ p) →
      (∀ v ∈ Icc R (2*R), ∀ w' ∈ Icc S (2*S), w v w' ≠ 0 →
        ∀ i ∈ I, Nat.Coprime i (v*w')) →
      ThirdAt P X margin u C₃ M N Q R S I w →
      ‖∑ q' ∈ Icc Q (2*Q), ∑ r' ∈ Icc R (2*R), ∑ s' ∈ Icc S (2*S),
          a q' * w r' s' * highRect I J (q'*r'*s') (blockCutoff X A B)‖ ≤
        blockConstant B * X / (Real.log X)^A := by
  let D := blockErrorPower A B
  let Ccut := blockCutoffPower A B
  have hm : 0 < margin := by linarith
  have hδ : 0 < dispDelta margin u := dispDelta_pos hm hu
  obtain ⟨C₂,hC₂,hTwo⟩ := ChenTriangle.mixedTwo_power P
  have hPB := on_nat (eventually_powerBudget hm hm₁ hu hP')
  have hD₁ := on_nat (eventually_divisor_power_divK (j := 1) hm hu)
  have hDB := on_nat (eventually_divisor_power_divK (j := B) hm hu)
  have hDB' := on_nat (eventually_divisor_power_divK (j := B+1) hm hu)
  have hcut := on_nat (eventually_cutoff_rough Ccut hu)
  have hln := on_nat (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)))
  have hsmall₂ := on_nat (eventually_normalize_block_error Ccut 4 D C₂ hδ)
  have hsmall₃ := on_nat (eventually_normalize_block_error Ccut 0 D C₃ hδ)
  have hmain := on_nat (ChenTriangle.main_power D B Ccut (by simp [D, Ccut, blockErrorPower, blockCutoffPower]))
  obtain ⟨C₁,hC₁,hOne⟩ := ChenTriangle.firstOne_power
  have hsmall₁ := on_nat (eventually_normalize_block_error Ccut 6 D C₁ hδ)

  filter_upwards [hPB,hD₁,hDB,hDB',hcut,hln,hsmall₁,hsmall₂,hsmall₃,hmain,
    eventually_ge_atTop (16 : ℕ)] with X pb hτ hτB hτB' hcut' hlog hep₁ hep₂ hep₃ hv hX
  intro t q N U Q R S I J a w sc hshort hN₁ hQ' hNMhi hratio hi hJ ha hao hw hwo hwr hwc h3
  let L : ℕ := blockCutoff X A B
  let K : ℕ := dispK (X : ℝ) margin u
  let W : ℕ := dispW (X : ℝ) u
  let β := RChenETwo.splitWeight R S w
  let T := (bulkT R S).filter (fun z => β z ≠ 0)
  have hx : 1 ≤ (X : ℝ) := pb.x_ge
  have hN3 : 3 ≤ N := sc.hn
  have hU := sc.hm
  have hQ := sc.hq
  have hS := sc.hs
  have hL : 1 ≤ L := hcut'.1
  have hLW : L < W := hcut'.2.1
  have hT : T ⊆ bulkT R S := Finset.filter_subset _ _
  have hTpos : ∀ z ∈ T, 0 < z ∧ Odd z := by
    intro z hz
    obtain ⟨hI,hOdd⟩ := Finset.mem_filter.mp (hT hz)
    exact ⟨sc.tpos.trans (Finset.mem_Icc.mp hI).1, hOdd⟩
  have hz : ∀ z ∈ bulkT R S, z ∉ T → β z = 0 := by
    intro z hz₀ hnot
    exact by_contra fun hn => hnot (Finset.mem_filter.mpr ⟨hz₀, hn⟩)
  have hex (z : ℕ) (hz₀ : z ∈ T) :
      ∃ v ∈ Icc R (2*R), ∃ w' ∈ Icc S (2*S), z = v*w' ∧ w v w' ≠ 0 := by
    by_contra! hn
    apply (mem_filter.mp hz₀).2
    unfold β RChenETwo.splitWeight
    refine sum_eq_zero fun w' hw' => sum_eq_zero fun v hv => ?_
    split_ifs with he
    · exact hn v hv w' hw' he
    · rfl
  have hTw (z : ℕ) (hz₀ : z ∈ T) : roughModulus W z := by
    obtain ⟨v,hv,w',hw',he,hne⟩ := hex z hz₀
    rw [he]
    intro p hp hpd
    exact_mod_cast pb.w_le.trans (hwr v hv w' hw' hne p hp hpd)
  have hcop : ∀ i ∈ I, ∀ z ∈ T, Nat.Coprime i z := by
    intro i hi' z hz₀
    obtain ⟨v,hv,w',hw',he,hne⟩ := hex z hz₀
    rw [he]
    exact hwc v hv w' hw' hne i hi'
  have hX12 : (12 : ℝ)*(X : ℝ) ≤ (X : ℝ)^10 := by
    have hX16 : (16 : ℝ) ≤ X := by exact_mod_cast hX
    have hPow : (X : ℝ) ≤ (X : ℝ)^9 := by
      simpa only [pow_one] using pow_le_pow_right₀ hx (show 1 ≤ (9 : ℕ) by decide)
    have hX9 : (12 : ℝ) ≤ (X : ℝ)^9 := (by norm_num : (12 : ℝ) ≤ 16).trans (hX16.trans hPow)
    simpa only [pow_succ] using mul_le_mul_of_nonneg_right hX9 (by positivity : (0 : ℝ) ≤ X)
  have hτ6 (n : ℕ) (hn : n ≤ 6*U*N) : n.divisors.card ≤ K := by
    have hn' : (n : ℝ) ≤ 6*(U : ℝ)*N := by exact_mod_cast hn
    have hn'' : (n : ℝ) ≤ 12*(X : ℝ) := by nlinarith only [hn',hNMhi]
    simpa only [pow_one] using hτ n (hn''.trans hX12)
  have hτPair (m : ℕ) (hm' : m ∈ Icc 1 (3*U)) (i : ℕ) (hi' : i ∈ I) :
      (m*i-2).divisors.card ≤ K := by
    apply hτ6
    have hh := Nat.mul_le_mul (Finset.mem_Icc.mp hm').2 (hi i hi').2.2
    have hh' : (3*U)*(2*N) = 6*U*N := by ring
    exact (Nat.sub_le _ _).trans (hh.trans_eq hh')
  have hXt : (X : ℝ) ≤ (X : ℝ)^10 :=
    (show (X : ℝ) ≤ 12*(X : ℝ) by linarith).trans hX12
  have hprodT (v w' : ℕ) (hv' : v ∈ Icc R (2*R)) (hw' : w' ∈ Icc S (2*S)) :
      ((v*w' : ℕ) : ℝ) ≤ (X : ℝ)^10 := by
    have hh₀ := Nat.mul_le_mul (Finset.mem_Icc.mp hv').2 (Finset.mem_Icc.mp hw').2
    have hh₁ : v*w' ≤ 4*(R*S) := hh₀.trans_eq (by ring)
    exact (show ((v*w' : ℕ) : ℝ) ≤ ((4*(R*S) : ℕ) : ℝ) by exact_mod_cast hh₁).trans
      (sc.tbound.trans hXt)
  have hτT (z : ℕ) (hz : z ∈ bulkT R S) : (z : ℝ) ≤ (X : ℝ)^10 := by
    have hh : (z : ℝ) ≤ ((4*(R*S) : ℕ) : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).2
    exact hh.trans (sc.tbound.trans hXt)
  have hτbulk (z : ℕ) (hz : z ∈ bulkT R S) : z.divisors.card ≤ K := by
    simpa only [pow_one] using hτ z (hτT z hz)
  have hβbound (z : ℕ) (hz : z ∈ T) : ‖β z‖ ≤ (K : ℝ)^2 := by
    have hh := splitWeight_norm_divisors (R := R) w B hS (hTpos z hz).1 hw
    have h' : ‖β z‖ ≤ (K : ℝ) := hh.trans (by exact_mod_cast hτB' z (hτT z (hT hz)))
    exact h'.trans (by have hK : (1 : ℝ) ≤ K := by exact_mod_cast pb.k_ge
                       nlinarith [mul_le_mul_of_nonneg_left hK (show (0 : ℝ) ≤ K by positivity)])
  have hwBound (v : ℕ) (hv' : v ∈ Icc R (2*R)) (w' : ℕ) (hw' : w' ∈ Icc S (2*S)) :
      ‖w v w'‖ ≤ K := (hw v w').trans (by exact_mod_cast hτB _ (hprodT v w' hv' hw'))
  have hqI (q' : ℕ) (hq' : q' ∈ RChenETwo.qWindow Q) (i : ℕ) (hi' : i ∈ I) : i.Coprime q' := by
    obtain ⟨hq₁,hq₂⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1
    exact (hi i hi').1.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hq₁ ((hq₂.trans_lt sc.hq_lt).trans (hi i hi').2.1))
  let E : ℝ := (U : ℝ)*N^2/Q/(Real.log (X : ℝ))^D
  have hEcoeff : 0 ≤ (U : ℝ)*N^2/Q := by positivity
  have h₁ : ‖firstOne I T β Q U L - fixedZero1 I T β Q U L‖ ≤ E := by
    have hh := hOne sc pb hL hLW hi hT hcop hTw
      (fun n hn => by simpa only [pow_one] using hτ n hn) hβbound
    exact block_remove_cap (i := 2) (j := 6) (e := 6) pb.k_ge hL hx
      hEcoeff hC₁.le (by decide) le_rfl hh hep₁
  have h₂ : ‖mixedTwo I T β Q U L - fixedZero2 I T β Q U L‖ ≤ E := by
    have hh := hTwo sc pb hm₁ hratio hLW hi hT hcop hTw hτ6 hβbound
    exact block_remove_cap (i := 4) (j := 2) (e := 4) pb.k_ge hL hx
      hEcoeff hC₂.le le_rfl (by decide) hh hep₂
  have h₃ : ‖smoothThree I β U Q R S - zero3full I β U Q R S‖ ≤ E := by
    have hh := h3 sc pb hshort hN₁ hQ' hN3 hi hT hcop hz hTw hτbulk hτPair hwBound
    exact block_remove_cap (i := 0) (j := 0) (e := 0) pb.k_ge hL hx
      hEcoeff hC₃.le le_rfl le_rfl (by simpa only [pow_zero, mul_one] using hh) hep₃
  have hVmain := hv sc hm₀ hshort hN₁ hQ' hi hw
  rw [← highBlock_fold I J a w Q R S L T hT hz
    (fun q' _ hqo => hao q' hqo) (fun v _ w' _ h => hwo v w' h)]
  exact highBlock_envelope I J T a β A B hQ hU hL hJ hT hTpos hz hqI ha
    (zero_lt_one.trans_le hlog) (sc.q_log hlog) (hNMhi.trans (by linarith))
    h₁ h₂ h₃ hVmain

end
end ChenTriangle

end PartDispMainBox

section PartDispMainWeights

open Finset Filter TwinSwitch TwinSwitch.RChenDisp
open scoped Classical

namespace ChenTriangle

private lemma sum_abs_real_of_subsets {ι : Type*} (J : Finset ι) (f : ι → ℝ) {E : ℝ}
    (h : ∀ U ⊆ J, |∑ j ∈ U, f j| ≤ E) :
    ∑ j ∈ J, |f j| ≤ 2*E := by
  classical
  let P := fun j => 0 ≤ f j
  have hp := (abs_le.mp (h (J.filter P) (filter_subset _ _))).2
  have hn := (abs_le.mp (h (J.filter fun j => ¬P j) (filter_subset _ _))).1
  rw [← sum_filter_add_sum_filter_not J P]
  rw [sum_congr rfl (fun j hj => abs_of_nonneg (show 0 ≤ f j from (mem_filter.mp hj).2))]
  rw [sum_congr (s₁ := J.filter fun j => ¬P j) rfl
    (fun j hj => abs_of_neg (lt_of_not_ge (show ¬0 ≤ f j from (mem_filter.mp hj).2)))]
  rw [sum_neg_distrib]
  linarith

/-- A uniform estimate on all long subsets controls arbitrary complex weights
on that interval. The factor four accounts for the two signs of each coordinate. -/
theorem norm_long_weighted_of_subsets {ι : Type*} (J : Finset ι)
    (γ f : ι → ℂ) {E : ℝ} (hγ : ∀ m ∈ J, ‖γ m‖ ≤ 1)
    (h : ∀ U ⊆ J, ‖∑ m ∈ U, f m‖ ≤ E) :
    ‖∑ m ∈ J, γ m * f m‖ ≤ 4*E := by
  have hre := sum_abs_real_of_subsets J (fun m => (f m).re) (E := E) (by
    intro U hU
    rw [← Complex.re_sum]
    exact (Complex.abs_re_le_norm _).trans (h U hU))
  have him := sum_abs_real_of_subsets J (fun m => (f m).im) (E := E) (by
    intro U hU
    rw [← Complex.im_sum]
    exact (Complex.abs_im_le_norm _).trans (h U hU))
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ m ∈ J, (|(f m).re| + |(f m).im|) := by
      refine sum_le_sum fun m hm => ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hγ m hm)).trans
        (Complex.norm_le_abs_re_add_abs_im _)
    _ ≤ _ := by rw [sum_add_distrib]; linarith

lemma sum_discPrimeRect_singleton (I J : Finset ℕ) {d : ℕ} (ho : Odd d) :
    (∑ m ∈ J, (discPrimeRect I {m} d : ℂ)) = (discPrimeRect I J d : ℂ) := by
  let : NeZero d := ⟨ho.pos.ne'⟩
  simp_rw [discPrimeRect_eq_char _ _ ho, sum_singleton]

lemma sum_lowRect_singleton (I J : Finset ℕ) {d : ℕ} (ho : Odd d) (L : ℕ) :
    (∑ m ∈ J, lowRect I {m} d L) = lowRect I J d L := by
  let : NeZero d := ⟨ho.pos.ne'⟩
  simp_rw [lowRect_eq, sum_singleton]

lemma sum_highRect_singleton (I J : Finset ℕ) {d : ℕ} (ho : Odd d) (L : ℕ) :
    (∑ m ∈ J, highRect I {m} d L) = highRect I J d L := by
  simp only [highRect, sum_sub_distrib, sum_discPrimeRect_singleton I J ho,
    sum_lowRect_singleton I J ho]

/-- The outer columns may carry arbitrary linked secondary weights.
The long weight is independent of the three modulus columns. -/
theorem norm_three_weighted_of_subsets (J Q R S : Finset ℕ)
    (γ a : ℕ → ℂ) (w : ℕ → ℕ → ℂ) (F : Finset ℕ → ℕ → ℂ) {E : ℝ}
    (hγ : ∀ m ∈ J, ‖γ m‖ ≤ 1)
    (ho : ∀ q ∈ Q, ∀ r ∈ R, ∀ s ∈ S, a q * w r s ≠ 0 → Odd (q*r*s))
    (hF : ∀ U ⊆ J, ∀ d, Odd d → (∑ m ∈ U, F {m} d) = F U d)
    (h : ∀ U ⊆ J, ‖∑ q ∈ Q, ∑ r ∈ R, ∑ s ∈ S, a q*w r s*F U (q*r*s)‖ ≤ E) :
    ‖∑ q ∈ Q, ∑ r ∈ R, ∑ s ∈ S,
      a q*w r s*∑ m ∈ J, γ m*F {m} (q*r*s)‖ ≤ 4*E := by
  let f := fun m => ∑ q ∈ Q, ∑ r ∈ R, ∑ s ∈ S, a q*w r s*F {m} (q*r*s)
  have hs (U : Finset ℕ) (g : ℕ → ℂ) :
      (∑ q ∈ Q, ∑ r ∈ R, ∑ s ∈ S, a q*w r s*∑ m ∈ U, g m*F {m} (q*r*s)) =
        ∑ m ∈ U, g m*f m := by
    simpa only [f, sum_product, mul_sum, mul_left_comm (g _)] using
      (sum_comm (s := Q ×ˢ R ×ˢ S) (t := U)
        (f := fun p m => a p.1 * w p.2.1 p.2.2 * (g m * F {m} (p.1*p.2.1*p.2.2))))
  rw [hs]
  apply norm_long_weighted_of_subsets J γ f hγ
  intro U hU
  have hu := hs U (fun _ => 1)
  simp only [one_mul] at hu
  rw [← hu]
  refine le_trans (le_of_eq ?_) (h U hU)
  congr 1
  refine sum_congr rfl fun q hq => sum_congr rfl fun r hr => sum_congr rfl fun s hs' => ?_
  by_cases hzero : a q*w r s = 0
  · simp [hzero]
  rw [hF U hU _ (ho q hq r hr s hs' hzero)]

theorem dyadic_high_weighted (A B P : ℕ) {margin u C₃ : ℝ}
    (hm₀ : 1/10^8 ≤ margin) (hm₁ : margin ≤ 1) (hu : 0 < u)
    (hP' : 20 ≤ (P:ℝ)*margin/100) (hC₃ : 0 < C₃) :
    ∀ᶠ X : ℕ in atTop,
    ∀ {t q : ℝ} {N M Q R S : ℕ} {I J : Finset ℕ} {γ a : ℕ → ℂ} {w : ℕ → ℕ → ℂ},
      MomentBounds X (dispY X margin) M N Q R S →
      q+margin ≤ t → (X:ℝ)^t/2 ≤ N → (Q:ℝ) ≤ 2*(X:ℝ)^q →
      (N:ℝ)*M ≤ 2*(X:ℝ) →
      ((R*S:ℕ):ℝ)*Real.sqrt (N:ℝ)/M ≤ 3*(X:ℝ)^(-(1/20:ℝ)) →
      (∀ i ∈ I, i.Prime ∧ N < i ∧ i ≤ 2*N) → J ⊆ Icc M (2*M) →
      (∀ m ∈ J, ‖γ m‖ ≤ 1) →
      (∀ n, ‖a n‖ ≤ (n.divisors.card:ℝ)^B) →
      (∀ n, ¬ Odd n → a n = 0) →
      (∀ v w', ‖w v w'‖ ≤ ((v*w').divisors.card:ℝ)^B) →
      (∀ v w', ¬ Odd (v*w') → w v w' = 0) →
      (∀ v ∈ Icc R (2*R), ∀ w' ∈ Icc S (2*S), w v w' ≠ 0 →
        ∀ p : ℕ, p.Prime → p ∣ v*w' → (X:ℝ)^u ≤ p) →
      (∀ v ∈ Icc R (2*R), ∀ w' ∈ Icc S (2*S), w v w' ≠ 0 →
        ∀ i ∈ I, Nat.Coprime i (v*w')) →
      ThirdAt P X margin u C₃ M N Q R S I w →
      ‖∑ q' ∈ Icc Q (2*Q), ∑ r' ∈ Icc R (2*R), ∑ s' ∈ Icc S (2*S),
          a q' * w r' s' * ∑ m ∈ J, γ m * highRect I {m} (q'*r'*s') (blockCutoff X A B)‖ ≤
        4*(blockConstant B * X / (Real.log X)^A) := by

  filter_upwards [dyadic_high A B P hm₀ hm₁ hu hP' hC₃] with X h
  intro t q N M Q R S I J γ a w sc hshort hN hQ hNM hratio hi hJ hγ ha hao hw hwo hwr hwc h3
  refine norm_three_weighted_of_subsets J (Icc Q (2*Q)) (Icc R (2*R)) (Icc S (2*S))
    γ a w (fun U d => highRect I U d (blockCutoff X A B)) hγ ?_ ?_ ?_
  · intro q' _ r' _ s' _ hne
    have hq' : Odd q' := by
      by_contra hq
      exact hne (by rw [hao _ hq,zero_mul])
    have ht' : Odd (r'*s') := by
      by_contra ht
      exact hne (by rw [hwo _ _ ht,mul_zero])
    rw [Nat.mul_assoc]
    exact hq'.mul ht'
  · exact fun U _ _ ho => sum_highRect_singleton I U ho _
  · exact fun U hU => h sc hshort hN hQ hNM hratio hi (hU.trans hJ) ha hao hw hwo hwr hwc h3

end ChenTriangle

end PartDispMainWeights

section PartDispMainRect

open Filter Finset TwinSwitch TwinSwitch.RChenDisp
open scoped Classical

namespace ChenTriangle

private lemma angle_nat {p : ℝ → Prop} (h : ∀ᶠ x : ℝ in atTop, p x) :
    ∀ᶠ X : ℕ in atTop, p (X : ℝ) :=
  tendsto_natCast_atTop_atTop.eventually h

private lemma dyadic_low_inputs {x : ℝ} {M N Q R S V : ℕ} {J : Finset ℕ}
    (hm : 1 ≤ M) (hq : 1 ≤ Q) (hr : 1 ≤ R) (hs : 1 ≤ S)
    (hJ : J ⊆ Icc M (2*M)) (hV : V ≤ 2*N)
    (hMN : (N:ℝ)*M ≤ 2*x) (hprod : 8*(Q:ℝ)*R*S ≤ x) :
    (J.card:ℝ)*V ≤ 8*x ∧
    (∀ b ∈ Icc Q (2*Q), ∀ v ∈ Icc R (2*R), ∀ w ∈ Icc S (2*S),
      b*v*w ∈ Icc 1 ⌊x⌋₊) := by
  constructor
  · have hc : J.card ≤ 2*M := (card_le_card hJ).trans (by rw [Nat.card_Icc]; omega)
    calc
      _ ≤ (2*(M:ℝ))*(2*(N:ℝ)) := by exact_mod_cast Nat.mul_le_mul hc hV
      _ = 4*((N:ℝ)*M) := by ring
      _ ≤ 8*x := by linarith
  · intro b hb v hv w hw
    obtain ⟨hb₁,hb₂⟩ := mem_Icc.mp hb
    obtain ⟨hv₁,hv₂⟩ := mem_Icc.mp hv
    obtain ⟨hw₁,hw₂⟩ := mem_Icc.mp hw
    refine mem_Icc.mpr ⟨Nat.mul_pos (Nat.mul_pos (hq.trans hb₁) (hr.trans hv₁))
      (hs.trans hw₁), Nat.le_floor ?_⟩
    calc
      _ ≤ 2*(Q:ℝ)*(2*(R:ℝ))*(2*(S:ℝ)) := by
        exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul hb₂ hv₂) hw₂
      _ = 8*(Q:ℝ)*R*S := by ring
      _ ≤ _ := hprod

/-- The true rectangular discrepancy for arbitrary long subsets.
The only remaining analytic input is the third smooth moment. -/
theorem dyadic_rect (A B P : ℕ) {margin u C₃ : ℝ}
    (hm₀ : 1/10^8 ≤ margin) (hm₁ : margin ≤ 1) (hu : 0 < u)
    (hP : 20 ≤ (P:ℝ)*margin/100) (hC₃ : 0 < C₃) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ {t q r s : ℝ} {N M V Q R S : ℕ} {J : Finset ℕ} {a : ℕ → ℂ} {w : ℕ → ℕ → ℂ},
      28/100 ≤ t → t ≤ 44/100 → TripleShape margin t q r s →
      (X:ℝ)^t/2 ≤ N → (N:ℝ) ≤ 2*(X:ℝ)^t →
      (X:ℝ)/3 ≤ (N:ℝ)*M → (N:ℝ)*M ≤ 2*(X:ℝ) →
      N ≤ V → V ≤ 2*N → J ⊆ Icc M (2*M) →
      1 ≤ Q → (Q:ℝ) ≤ 2*(X:ℝ)^q → 1 ≤ R → (R:ℝ) ≤ 2*(X:ℝ)^r →
      1 ≤ S → (S:ℝ) ≤ 2*(X:ℝ)^s →
      (∀ n, ‖a n‖ ≤ (n.divisors.card:ℝ)^B) →
      (∀ n, ¬ Odd n → a n = 0) →
      (∀ v w', ‖w v w'‖ ≤ ((v*w').divisors.card:ℝ)^B) →
      (∀ v w', ¬ Odd (v*w') → w v w' = 0) →
      (∀ v ∈ Icc R (2*R), ∀ w' ∈ Icc S (2*S), w v w' ≠ 0 →
        ∀ p : ℕ, p.Prime → p ∣ v*w' → (X:ℝ)^u ≤ p) →
      (∀ v ∈ Icc R (2*R), ∀ w' ∈ Icc S (2*S), w v w' ≠ 0 →
        ∀ i ∈ (Ioc N V).filter Nat.Prime, Nat.Coprime i (v*w')) →
      ThirdAt P X margin u C₃ M N Q R S ((Ioc N V).filter Nat.Prime) w →
      ‖∑ q' ∈ Icc Q (2*Q), ∑ r' ∈ Icc R (2*R), ∑ s' ∈ Icc S (2*S),
          a q' * w r' s' * (discPrimeRect ((Ioc N V).filter Nat.Prime) J (q'*r'*s') : ℂ)‖ ≤
        C * X / (Real.log X)^A := by
  have hm : 0 < margin := by linarith
  obtain ⟨C,hC,hlo⟩ := eventually_linked_lowRect A B (blockCutoffPower A B)
  refine ⟨blockConstant B+C, add_pos (blockConstant_pos B) hC, ?_⟩
  filter_upwards [dyadic_high A B P hm₀ hm₁ hu hP hC₃, angle_nat hlo,
    angle_nat (eventually_moments_shape hm hm₁),
    angle_nat (eventually_cutoff_rough (blockCutoffPower A B) hu),
    eventually_ge_atTop (1:ℕ)] with X hhigh hlow hgeom hcut hX
  intro t q r s N M V Q R S J a w ht ht' h hn hn' hnm hnm' hV hV' hJ hQ hq hR hr hS hs
    ha hao hw hwo hwr hwc h3
  obtain ⟨sc,hratio,_,hN,hprod⟩ := hgeom ht ht' h hn hn' hnm hQ hq hR hr hS hs
  let I := (Ioc N V).filter Nat.Prime
  let L := blockCutoff X A B
  have hi : ∀ i ∈ I, i.Prime ∧ N < i ∧ i ≤ 2*N := by
    intro i hi'
    obtain ⟨hI,hp⟩ := mem_filter.mp hi'
    exact ⟨hp,(mem_Ioc.mp hI).1,(mem_Ioc.mp hI).2.trans hV'⟩
  have hcop : ∀ b ∈ Icc Q (2*Q), ∀ v ∈ Icc R (2*R), ∀ z ∈ Icc S (2*S),
      a b*w v z ≠ 0 → ∀ i ∈ I, Nat.Coprime i (b*v*z) := by
    intro b hb v hv z hz hne i hi'
    have hb₀ := hQ.trans (mem_Icc.mp hb).1
    have hib : Nat.Coprime i b := (hi i hi').1.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hb₀ (by
        have := sc.hq_lt
        have := (mem_Icc.mp hb).2
        have := (hi i hi').2.1
        omega))
    rw [Nat.mul_assoc]
    exact Nat.coprime_mul_iff_right.mpr
      ⟨hib,hwc v hv z hz (fun he => hne (by rw [he,mul_zero])) i hi'⟩
  obtain ⟨hJV,hprod'⟩ := dyadic_low_inputs sc.hm hQ hR hS hJ hV' hnm' hprod
  have hL : (L:ℝ) ≤ (Real.log (X:ℝ))^(blockCutoffPower A B) := hcut.2.2
  have hD : 1 ≤ ⌊(X:ℝ)⌋₊ := by simpa using hX
  have hlow' := hlow hD (Nat.floor_le (Nat.cast_nonneg _)) hN hV hV' hJV hL hprod' ha hw hcop
  have hhigh' := hhigh sc h.short hn hq hnm' hratio hi hJ ha hao hw hwo hwr hwc h3
  have he (d : ℕ) : (discPrimeRect I J d : ℂ) = highRect I J d L + lowRect I J d L :=
    (sub_add_cancel _ _).symm
  change ‖∑ q' ∈ Icc Q (2*Q), ∑ r' ∈ Icc R (2*R), ∑ s' ∈ Icc S (2*S),
    a q'*w r' s'*(discPrimeRect I J (q'*r'*s') : ℂ)‖ ≤ _
  simp only [he, mul_add, sum_add_distrib]
  refine (norm_add_le _ _).trans ((add_le_add hhigh' hlow').trans_eq ?_)
  ring

theorem dyadic_rect_weighted (A B P : ℕ) {margin u C₃ : ℝ}
    (hm₀ : 1/10^8 ≤ margin) (hm₁ : margin ≤ 1) (hu : 0 < u)
    (hP : 20 ≤ (P:ℝ)*margin/100) (hC₃ : 0 < C₃) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ {t q r s : ℝ} {N M V Q R S : ℕ} {J : Finset ℕ} {γ a : ℕ → ℂ} {w : ℕ → ℕ → ℂ},
      28/100 ≤ t → t ≤ 44/100 → TripleShape margin t q r s →
      (X:ℝ)^t/2 ≤ N → (N:ℝ) ≤ 2*(X:ℝ)^t →
      (X:ℝ)/3 ≤ (N:ℝ)*M → (N:ℝ)*M ≤ 2*(X:ℝ) →
      N ≤ V → V ≤ 2*N → J ⊆ Icc M (2*M) →
      1 ≤ Q → (Q:ℝ) ≤ 2*(X:ℝ)^q → 1 ≤ R → (R:ℝ) ≤ 2*(X:ℝ)^r →
      1 ≤ S → (S:ℝ) ≤ 2*(X:ℝ)^s →
      (∀ m ∈ J, ‖γ m‖ ≤ 1) →
      (∀ n, ‖a n‖ ≤ (n.divisors.card:ℝ)^B) →
      (∀ n, ¬ Odd n → a n = 0) →
      (∀ v w', ‖w v w'‖ ≤ ((v*w').divisors.card:ℝ)^B) →
      (∀ v w', ¬ Odd (v*w') → w v w' = 0) →
      (∀ v ∈ Icc R (2*R), ∀ w' ∈ Icc S (2*S), w v w' ≠ 0 →
        ∀ p : ℕ, p.Prime → p ∣ v*w' → (X:ℝ)^u ≤ p) →
      (∀ v ∈ Icc R (2*R), ∀ w' ∈ Icc S (2*S), w v w' ≠ 0 →
        ∀ i ∈ (Ioc N V).filter Nat.Prime, Nat.Coprime i (v*w')) →
      ThirdAt P X margin u C₃ M N Q R S ((Ioc N V).filter Nat.Prime) w →
      ‖∑ q' ∈ Icc Q (2*Q), ∑ r' ∈ Icc R (2*R), ∑ s' ∈ Icc S (2*S),
          a q' * w r' s' * ∑ m ∈ J, γ m * (discPrimeRect ((Ioc N V).filter Nat.Prime) {m} (q'*r'*s') : ℂ)‖ ≤
        C * X / (Real.log X)^A := by

  obtain ⟨C,hC,h₀⟩ := dyadic_rect A B P hm₀ hm₁ hu hP hC₃
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [h₀] with X h
  intro t q r s N M V Q R S J γ a w ht ht' hshape hn hn' hnm hnm' hv hv' hJ
    hQ hq hR hr hS hs hγ ha hao hw hwo hwr hwc h3
  rw [show 4*C*X/(Real.log X)^A = 4*(C*X/(Real.log X)^A) by ring]
  refine norm_three_weighted_of_subsets J (Icc Q (2*Q)) (Icc R (2*R)) (Icc S (2*S))
    γ a w (fun U d => (discPrimeRect ((Ioc N V).filter Nat.Prime) U d : ℂ)) hγ ?_ ?_ ?_
  · intro q' _ r' _ s' _ hne
    have hq' : Odd q' := by
      by_contra hq
      exact hne (by rw [hao _ hq,zero_mul])
    have ht' : Odd (r'*s') := by
      by_contra ht
      exact hne (by rw [hwo _ _ ht,mul_zero])
    rw [Nat.mul_assoc]
    exact hq'.mul ht'
  · exact fun U _ _ ho => sum_discPrimeRect_singleton _ U ho
  · exact fun U hU => h ht ht' hshape hn hn' hnm hnm' hv hv' (hU.trans hJ)
      hQ hq hR hr hS hs ha hao hw hwo hwr hwc h3

end ChenTriangle

end PartDispMainRect

section PartDispMainRanges

open Filter Finset TwinSwitch TwinSwitch.RChenDisp Dyadic2k.RI
open scoped Classical

namespace ChenTriangle

noncomputable section

/-- Only boxes meeting the large-modulus range require a spectral estimate.
The exact secondary weights in the boxes include the endpoint cuts. -/
def ThirdRange (P : ℕ) (x margin u δ C : ℝ) (M N D₁ D₂ D₃ : ℕ) (I : Finset ℕ)
    (w : ℕ → ℕ → ℂ) : Prop :=
  ∀ i ∈ dyadIndices D₁, ∀ j ∈ dyadIndices D₂, ∀ k ∈ dyadIndices D₃,
    x^(1/2-δ) < 8*(2:ℝ)^i*2^j*2^k →
    ThirdAt P x margin u C M N (2^i) (2^j) (2^k) I (dyadPairWeight D₂ D₃ j k w)

lemma dyadPairWeight_mul (D₂ D₃ j k : ℕ) (b c : ℕ → ℂ) :
    dyadPairWeight D₂ D₃ j k (fun r s => b r*c s) =
      (fun r s => dyadWeight D₂ j b r * dyadWeight D₃ k c s) := by
  funext r s
  by_cases hr : dyadCut D₂ j r <;> by_cases hs : dyadCut D₃ k s <;>
    simp [dyadWeight, dyadPairWeight, hr, hs]

lemma dyad_rpow_bound {D X : ℕ} {a : ℝ} {j : ℕ}
    (hx : 1 ≤ (X:ℝ)) (ha : 0 ≤ a) (hD : (D:ℝ) ≤ 2*(X:ℝ)^a)
    (hj : j ∈ dyadIndices D) :
    ((2^j : ℕ) : ℝ) ≤ 2*(X:ℝ)^a := by
  have hp : 1 ≤ (X:ℝ)^a := Real.one_le_rpow hx ha
  have hh : ((2^j:ℕ):ℝ) ≤ ((max 1 D:ℕ):ℝ) := Nat.cast_le.mpr (dyad_scale_le hj)
  rw [Nat.cast_max,Nat.cast_one] at hh
  exact hh.trans (max_le (by linarith) hD)

lemma dyad_alpha_odd (D j : ℕ) (α : ℕ → ℂ) (n : ℕ) (hn : ¬Odd n) :
    dyadWeight D j α n = 0 :=
  ite_eq_right (fun h : dyadCut D j n => hn h.2.2)

lemma dyad_beta_odd (D₂ D₃ j k : ℕ) (β : ℕ → ℕ → ℂ) (v w : ℕ)
    (hn : ¬Odd (v*w)) : dyadPairWeight D₂ D₃ j k β v w = 0 :=
  ite_eq_right (fun h : dyadCut D₂ j v ∧ dyadCut D₃ k w => hn (h.1.2.2.mul h.2.2.2))

lemma dyad_weight_mem {D i n : ℕ} {α : ℕ → ℂ} (hn : n ∈ Icc (2^i) (2*2^i))
    (h : dyadWeight D i α n ≠ 0) : n ∈ oddModuli D ∧ α n ≠ 0 := by
  have hcut : dyadCut D i n := by
    by_contra hc
    exact h (ite_eq_right hc)
  exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨(dyad_scale_pos i).trans (mem_Icc.mp hn).1,
    hcut.1⟩,hcut.2.2⟩,fun he => h (by simp [dyadWeight,hcut,he])⟩

lemma dyad_pair_mem {D₂ D₃ j k v w : ℕ} {β : ℕ → ℕ → ℂ}
    (hv : v ∈ Icc (2^j) (2*2^j)) (hw : w ∈ Icc (2^k) (2*2^k))
    (h : dyadPairWeight D₂ D₃ j k β v w ≠ 0) :
    v ∈ oddModuli D₂ ∧ w ∈ oddModuli D₃ ∧ β v w ≠ 0 := by
  have hc : dyadCut D₂ j v ∧ dyadCut D₃ k w := by
    by_contra hn
    exact h (ite_eq_right hn)
  exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨(dyad_scale_pos j).trans (mem_Icc.mp hv).1,
    hc.1.1⟩,hc.1.2.2⟩,mem_filter.mpr ⟨mem_Icc.mpr ⟨(dyad_scale_pos k).trans
    (mem_Icc.mp hw).1,hc.2.1⟩,hc.2.2.2⟩,fun he => h (by simp [dyadPairWeight,he])⟩

lemma triple_dyad_count {X A D₁ D₂ D₃ : ℕ} {C : ℝ}
    (hx : 1 ≤ (X:ℝ)) (hl : 1 ≤ Real.log (X:ℝ)) (hc : 0 ≤ C)
    (h₁ : (D₁:ℝ) ≤ 2*X) (h₂ : (D₂:ℝ) ≤ 2*X) (h₃ : (D₃:ℝ) ≤ 2*X) :
    ((dyadIndices D₁).card:ℝ)*(dyadIndices D₂).card*(dyadIndices D₃).card*
      (C*X/(Real.log (X:ℝ))^(A+3)) ≤
      ((2+(Real.log 2)⁻¹)^3*C)*X/(Real.log (X:ℝ))^A := by
  let K := 2+(Real.log 2)⁻¹
  have hk : 0 ≤ K := by dsimp [K]; positivity
  have hp := zero_lt_one.trans_le hl
  have hd₁ := dyadIndices_card_le_log hx hl h₁
  have hd₂ := dyadIndices_card_le_log hx hl h₂
  have hd₃ := dyadIndices_card_le_log hx hl h₃
  calc
    _ ≤ (K*Real.log X)*(K*Real.log X)*(K*Real.log X)*(C*X/(Real.log X)^(A+3)) := by
      dsimp [K]
      gcongr
    _ = _ := by
      unfold K
      rw [pow_add]
      field_simp

end
end ChenTriangle

end PartDispMainRanges

section PartDispMainSmall

open Filter Finset TwinSwitch.RChenDisp
open scoped Classical

namespace ChenTriangle

/-- The small-modulus branch gives the exact discrepancy with its own
cutoff chosen to absorb the large-sieve loss. -/
theorem small_rect (A B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {P Q R J : Finset ℕ} {a : ℕ → ℂ} {b : ℕ → ℕ → ℂ} {D N V M : ℕ},
        1 ≤ D → 1 ≤ M → (D:ℝ) ≤ x^(1/2-δ) →
        x^(1/4:ℝ) ≤ N → x^(1/4:ℝ) ≤ M → (N:ℝ)*M ≤ 2*x →
        N ≤ V → V ≤ 2*N → J ⊆ Icc M (2*M) →
        (∀ p ∈ P, ∀ q ∈ Q, ∀ r ∈ R, p*q*r ∈ Icc 1 D) →
        (∀ p ∈ P, ∀ q ∈ Q, ∀ r ∈ R, a p*b q r ≠ 0 → Odd (p*q*r)) →
        (∀ p ∈ P, ∀ q ∈ Q, ∀ r ∈ R, a p*b q r ≠ 0 →
          ∀ n ∈ (Ioc N V).filter Nat.Prime, n.Coprime (p*q*r)) →
        (∀ p ∈ P, ∀ q ∈ Q, ∀ r ∈ R, a p*b q r ≠ 0 → ∀ m ∈ J, m.Coprime (p*q*r)) →
        (∀ p, ‖a p‖ ≤ (p.divisors.card:ℝ)^B) →
        (∀ q r, ‖b q r‖ ≤ ((q*r).divisors.card:ℝ)^B) →
        ‖∑ p ∈ P, ∑ q ∈ Q, ∑ r ∈ R, a p*b q r*
          (discPrimeRect ((Ioc N V).filter Nat.Prime) J (p*q*r) : ℂ)‖ ≤
          C*x/(Real.log x)^A := by
  let Z := 2*(A+2^(2*B+2)+3)
  obtain ⟨K,hK,hlo⟩ := eventually_linked_lowRect A B Z
  obtain ⟨C,hC,hhigh⟩ := eventually_small_highRect A B hδ
  refine ⟨C+K, by positivity, ?_⟩
  filter_upwards [hlo,hhigh,eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with x h₁ h₂ hx hl
  intro P Q R J a b D N V M hd hm hdx hn hm' hnm hv hv' hj hbound hodd hshort hlong ha hb
  let L := ⌊(Real.log x)^Z⌋₊
  let I := (Ioc N V).filter Nat.Prime
  have hL : 1 ≤ L := Nat.le_floor (by rw [Nat.cast_one]; exact one_le_pow₀ hl)
  have hL' : (Real.log x)^Z/2 ≤ L := by
    have hh : (Real.log x)^Z < (L:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [hh,(show (1:ℝ) ≤ L by exact_mod_cast hL)]
  have hL'' : (L:ℝ) ≤ (Real.log x)^Z := Nat.floor_le (by positivity)
  have hd' : (D:ℝ) ≤ x := by
    refine hdx.trans ?_
    simpa using Real.rpow_le_rpow_of_exponent_le hx (show 1/2-δ ≤ 1 by linarith)
  have hJV : (J.card:ℝ)*V ≤ 8*x := by
    have hc : J.card ≤ 2*M := (card_le_card hj).trans (by rw [Nat.card_Icc]; omega)
    calc
      _ ≤ (2*(M:ℝ))*(2*(N:ℝ)) := by exact_mod_cast Nat.mul_le_mul hc hv'
      _ = 4*((N:ℝ)*M) := by ring
      _ ≤ 8*x := by linarith
  have hi : I ⊆ Ioc N (2*N) := fun i h => mem_Ioc.mpr
    ⟨(mem_Ioc.mp (mem_filter.mp h).1).1,(mem_Ioc.mp (mem_filter.mp h).1).2.trans hv'⟩
  have hhigh' := h₂ hd hL hm hdx hn hm' (hnm.trans (by linarith)) hi hj hL'
    (fun p hp q hq r hr hne =>
      mem_filter.mpr ⟨hbound p hp q hq r hr,hodd p hp q hq r hr hne⟩)
    hshort hlong (fun p _ => ha p) (fun q _ r _ => hb q r)
  have hlow' := h₁ hd hd' hn hv hv' hJV hL'' hbound ha hb hshort
  have he (d : ℕ) : (discPrimeRect I J d : ℂ) = highRect I J d L + lowRect I J d L :=
    (sub_add_cancel _ _).symm
  change ‖∑ p ∈ P, ∑ q ∈ Q, ∑ r ∈ R, a p*b q r*(discPrimeRect I J (p*q*r) : ℂ)‖ ≤ _
  simp only [he, mul_add, sum_add_distrib]
  refine (norm_add_le _ _).trans ((add_le_add hhigh' hlow').trans_eq ?_)
  ring

end ChenTriangle

end PartDispMainSmall

section PartDispMainSplit

open Finset Filter TwinSwitch TwinSwitch.RChenDisp Dyadic2k.RI
open scoped Classical

namespace ChenTriangle

/-- The small branch uses the character large sieve. The high branch
is needed only beyond the chosen overlap threshold. -/
theorem dyadic_rect_all (A B P : ℕ) {margin u δ C₃ : ℝ}
    (hm₀ : 1/10^8 ≤ margin) (hm₁ : margin ≤ 1) (hu : 0 < u)
    (hδ : 0 < δ) (hP : 20 ≤ (P:ℝ)*margin/100) (hC₃ : 0 < C₃) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ {t q r s : ℝ} {N M V Q R S : ℕ} {J : Finset ℕ} {a : ℕ → ℂ} {w : ℕ → ℕ → ℂ},
      28/100 ≤ t → t ≤ 44/100 → TripleShape margin t q r s →
      (X:ℝ)^t/2 ≤ N → (N:ℝ) ≤ 2*(X:ℝ)^t →
      (X:ℝ)/3 ≤ (N:ℝ)*M → (N:ℝ)*M ≤ 2*(X:ℝ) →
      N ≤ V → V ≤ 2*N → J ⊆ Icc M (2*M) →
      1 ≤ Q → (Q:ℝ) ≤ 2*(X:ℝ)^q → 1 ≤ R → (R:ℝ) ≤ 2*(X:ℝ)^r →
      1 ≤ S → (S:ℝ) ≤ 2*(X:ℝ)^s →
      (∀ n, ‖a n‖ ≤ (n.divisors.card:ℝ)^B) →
      (∀ n, ¬ Odd n → a n = 0) →
      (∀ v w', ‖w v w'‖ ≤ ((v*w').divisors.card:ℝ)^B) →
      (∀ v w', ¬ Odd (v*w') → w v w' = 0) →
      (∀ v ∈ Icc R (2*R), ∀ w' ∈ Icc S (2*S), w v w' ≠ 0 →
        ∀ p : ℕ, p.Prime → p ∣ v*w' → (X:ℝ)^u ≤ p) →
      (∀ v ∈ Icc R (2*R), ∀ w' ∈ Icc S (2*S), w v w' ≠ 0 →
        ∀ i ∈ (Ioc N V).filter Nat.Prime, Nat.Coprime i (v*w')) →
      (∀ b ∈ Icc Q (2*Q), ∀ v ∈ Icc R (2*R), ∀ z ∈ Icc S (2*S), a b*w v z ≠ 0 →
        ∀ m ∈ J, Nat.Coprime m (b*v*z)) →
      ((X:ℝ)^(1/2-δ) < 8*(Q:ℝ)*R*S →
        ThirdAt P X margin u C₃ M N Q R S ((Ioc N V).filter Nat.Prime) w) →
      ‖∑ q' ∈ Icc Q (2*Q), ∑ r' ∈ Icc R (2*R), ∑ s' ∈ Icc S (2*S),
          a q' * w r' s' * (discPrimeRect ((Ioc N V).filter Nat.Prime) J (q'*r'*s') : ℂ)‖ ≤
        C * X / (Real.log X)^A := by
  obtain ⟨C,hC,hh⟩ := dyadic_rect A B P hm₀ hm₁ hu hP hC₃
  obtain ⟨K,hK,hs₀⟩ := small_rect A B hδ
  have hgeom₀ := eventually_moments_shape (by linarith : 0 < margin) hm₁
  refine ⟨C+K, by positivity, ?_⟩
  filter_upwards [hh,tendsto_natCast_atTop_atTop.eventually hs₀,
    tendsto_natCast_atTop_atTop.eventually hgeom₀,eventually_ge_atTop (1:ℕ)]
    with X hhigh hsmall hgeom hX
  intro t q r s N M V Q R S J a w ht ht' h hn hn' hnm hnm' hV hV' hJ hQ hq hR hr hS hs
    ha hao hw hwo hwr hwc hmc h3
  have hlog := Real.log_nonneg (by exact_mod_cast hX : 1 ≤ (X:ℝ))
  by_cases hsize : (X:ℝ)^(1/2-δ) < 8*(Q:ℝ)*R*S
  · refine (hhigh ht ht' h hn hn' hnm hnm' hV hV' hJ hQ hq hR hr hS hs
      ha hao hw hwo hwr hwc (h3 hsize)).trans ?_
    gcongr
    linarith
  obtain ⟨sc,_,_,hN,_⟩ := hgeom ht ht' h hn hn' hnm hQ hq hR hr hS hs
  let I := (Ioc N V).filter Nat.Prime
  have hi : ∀ i ∈ I, i.Prime ∧ N < i ∧ i ≤ 2*N := by
    intro i hi'
    obtain ⟨hI,hp⟩ := mem_filter.mp hi'
    exact ⟨hp,(mem_Ioc.mp hI).1,(mem_Ioc.mp hI).2.trans hV'⟩
  have hcop : ∀ b ∈ Icc Q (2*Q), ∀ v ∈ Icc R (2*R), ∀ z ∈ Icc S (2*S),
      a b*w v z ≠ 0 → ∀ i ∈ I, Nat.Coprime i (b*v*z) := by
    intro b hb v hv z hz hne i hi'
    have hb₀ := hQ.trans (mem_Icc.mp hb).1
    have hib : Nat.Coprime i b := (hi i hi').1.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hb₀ (by
        have := sc.hq_lt
        have := (mem_Icc.mp hb).2
        have := (hi i hi').2.1
        omega))
    rw [Nat.mul_assoc]
    exact Nat.coprime_mul_iff_right.mpr
      ⟨hib,hwc v hv z hz (fun he => hne (by rw [he,mul_zero])) i hi'⟩
  let D := 8*Q*R*S
  have hD : 1 ≤ D := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hQ) hR) hS
  have hD' : (D:ℝ) ≤ (X:ℝ)^(1/2-δ) := by
    unfold D
    push_cast
    exact le_of_not_gt hsize
  have hbound : ∀ b ∈ Icc Q (2*Q), ∀ v ∈ Icc R (2*R), ∀ z ∈ Icc S (2*S),
      b*v*z ∈ Icc 1 D := by
    intro b hb v hv z hz
    obtain ⟨hb₁,hb₂⟩ := mem_Icc.mp hb
    obtain ⟨hv₁,hv₂⟩ := mem_Icc.mp hv
    obtain ⟨hz₁,hz₂⟩ := mem_Icc.mp hz
    exact mem_Icc.mpr ⟨Nat.mul_pos (Nat.mul_pos (hQ.trans hb₁) (hR.trans hv₁)) (hS.trans hz₁),
      (Nat.mul_le_mul (Nat.mul_le_mul hb₂ hv₂) hz₂).trans_eq (by dsimp [D]; ring)⟩
  have hodd : ∀ b ∈ Icc Q (2*Q), ∀ v ∈ Icc R (2*R), ∀ z ∈ Icc S (2*S),
      a b*w v z ≠ 0 → Odd (b*v*z) := by
    intro b _ v _ z _ hne
    rw [Nat.mul_assoc]
    apply Odd.mul
    · by_contra h
      exact hne (by rw [hao _ h,zero_mul])
    · by_contra h
      exact hne (by rw [hwo _ _ h,mul_zero])
  refine (hsmall hD sc.hm hD' hN (hN.trans (Nat.cast_le.mpr sc.hNM)) hnm' hV hV' hJ
    hbound hodd hcop hmc ha hw).trans ?_
  gcongr
  linarith

end ChenTriangle

end PartDispMainSplit

section PartDispMainAggregate

open Filter Finset TwinSwitch TwinSwitch.RChenDisp Dyadic2k.RI
open scoped Classical

namespace ChenTriangle

lemma cut_oddModuli {D i n : ℕ} (h : dyadCut D i n) : n ∈ oddModuli D := by
  have hn : 1 ≤ n := h.2.2.pos
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hn,h.1⟩,h.2.2⟩

lemma dyadWeight_divisor {D i B : ℕ} {a : ℕ → ℂ}
    (ha : ∀ n ∈ oddModuli D, ‖a n‖ ≤ (n.divisors.card:ℝ)^B) (n : ℕ) :
    ‖dyadWeight D i a n‖ ≤ (n.divisors.card:ℝ)^B := by
  by_cases h : dyadCut D i n
  · exact (norm_dyadWeight_le D i a n).trans (ha n (cut_oddModuli h))
  · rw [dyadWeight,ite_eq_right h,norm_zero]
    positivity

lemma dyadPairWeight_divisor {D₂ D₃ j k B : ℕ} {w : ℕ → ℕ → ℂ}
    (hw : ∀ v ∈ oddModuli D₂, ∀ z ∈ oddModuli D₃, ‖w v z‖ ≤ ((v*z).divisors.card:ℝ)^B)
    (v z : ℕ) : ‖dyadPairWeight D₂ D₃ j k w v z‖ ≤ ((v*z).divisors.card:ℝ)^B := by
  by_cases h : dyadCut D₂ j v ∧ dyadCut D₃ k z
  · exact (norm_dyadPairWeight_le D₂ D₃ j k w v z).trans
      (hw v (cut_oddModuli h.1) z (cut_oddModuli h.2))
  · rw [dyadPairWeight,ite_eq_right h,norm_zero]
    positivity

/-- Full ranges for the three modulus columns. The spectral input is
restricted to the boxes above the large-sieve threshold. -/
theorem aggregate_rect (A B P : ℕ) {margin u δ C₃ : ℝ}
    (hm₀ : 1/10^8 ≤ margin) (hm₁ : margin ≤ 1) (hu : 0 < u)
    (hδ : 0 < δ) (hP : 20 ≤ (P:ℝ)*margin/100) (hC₃ : 0 < C₃) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ {t q r s : ℝ} {N M V D₁ D₂ D₃ : ℕ} {J : Finset ℕ} {a : ℕ → ℂ} {w : ℕ → ℕ → ℂ},
      28/100 ≤ t → t ≤ 44/100 → TripleShape margin t q r s →
      (X:ℝ)^t/2 ≤ N → (N:ℝ) ≤ 2*(X:ℝ)^t →
      (X:ℝ)/3 ≤ (N:ℝ)*M → (N:ℝ)*M ≤ 2*(X:ℝ) →
      N ≤ V → V ≤ 2*N → J ⊆ Icc M (2*M) →
      (D₁:ℝ) ≤ 2*(X:ℝ)^q → (D₂:ℝ) ≤ 2*(X:ℝ)^r → (D₃:ℝ) ≤ 2*(X:ℝ)^s →
      (∀ n ∈ oddModuli D₁, ‖a n‖ ≤ (n.divisors.card:ℝ)^B) →
      (∀ v ∈ oddModuli D₂, ∀ z ∈ oddModuli D₃, ‖w v z‖ ≤ ((v*z).divisors.card:ℝ)^B) →
      (∀ v ∈ oddModuli D₂, ∀ z ∈ oddModuli D₃, w v z ≠ 0 →
        ∀ p : ℕ, p.Prime → p ∣ v*z → (X:ℝ)^u ≤ p) →
      (∀ v ∈ oddModuli D₂, ∀ z ∈ oddModuli D₃, w v z ≠ 0 →
        ∀ i ∈ (Ioc N V).filter Nat.Prime, Nat.Coprime i (v*z)) →
      (∀ b ∈ oddModuli D₁, ∀ v ∈ oddModuli D₂, ∀ z ∈ oddModuli D₃, a b*w v z ≠ 0 →
        ∀ m ∈ J, Nat.Coprime m (b*v*z)) →
      ThirdRange P X margin u δ C₃ M N D₁ D₂ D₃ ((Ioc N V).filter Nat.Prime) w →
      ‖∑ b ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ z ∈ oddModuli D₃,
        a b*w v z*(discPrimeRect ((Ioc N V).filter Nat.Prime) J (b*v*z) : ℂ)‖ ≤
        C * X / (Real.log X)^A := by
  obtain ⟨C,hC,h⟩ := dyadic_rect_all (A+3) B P hm₀ hm₁ hu hδ hP hC₃
  have hl₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(2+(Real.log 2)⁻¹)^3*C,by positivity,?_⟩
  filter_upwards [h, (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1:ℝ)), eventually_ge_atTop (1:ℕ)] with X hbox hl hx
  intro t q r s N M V D₁ D₂ D₃ J a w ht ht' hshape hn hn' hnm hnm' hv hv' hJ
    hq hr hs ha hw hwr hwc hmc h3
  have hx₁ : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hmod := hshape.mod_product (by linarith)
  have hqq := hshape.q_nonneg
  have hrr := hshape.r_nonneg
  have hss := hshape.s_nonneg
  have hD {d : ℕ} {α : ℝ} (hd : (d:ℝ) ≤ 2*(X:ℝ)^α) (ha : α ≤ 1) :
      (d:ℝ) ≤ 2*(X:ℝ) :=
    hd.trans (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hx₁ ha).trans_eq
      (Real.rpow_one _)) (by norm_num))
  refine le_trans ?_ (triple_dyad_count (A := A) hx₁ hl hC.le
    (hD hq (by linarith)) (hD hr (by linarith)) (hD hs (by linarith)))
  refine norm_sum_dyad_linked_le D₁ D₂ D₃ a w
    (fun b v z => (discPrimeRect ((Ioc N V).filter Nat.Prime) J (b*v*z) : ℂ)) _ ?_
  intro i hi j hj k hk
  refine hbox ht ht' hshape hn hn' hnm hnm' hv hv' hJ
    (dyad_scale_pos i) (dyad_rpow_bound hx₁ hqq hq hi)
    (dyad_scale_pos j) (dyad_rpow_bound hx₁ hrr hr hj)
    (dyad_scale_pos k) (dyad_rpow_bound hx₁ hss hs hk)
    (dyadWeight_divisor (i:=i) ha)
    (dyad_alpha_odd D₁ i a)
    (dyadPairWeight_divisor (j:=j) (k:=k) hw)
    (dyad_beta_odd D₂ D₃ j k w) ?_ ?_ ?_ ?_
  · intro v hv₀ z hz₀ hne
    obtain ⟨hv₁,hz₁,hne'⟩ := dyad_pair_mem hv₀ hz₀ hne
    exact hwr v hv₁ z hz₁ hne'
  · intro v hv₀ z hz₀ hne
    obtain ⟨hv₁,hz₁,hne'⟩ := dyad_pair_mem hv₀ hz₀ hne
    exact hwc v hv₁ z hz₁ hne'
  · intro b hb v hv₀ z hz₀ hne
    obtain ⟨hb₁,hb'⟩ := dyad_weight_mem hb (left_ne_zero_of_mul hne)
    obtain ⟨hv₁,hz₁,hne'⟩ := dyad_pair_mem hv₀ hz₀ (right_ne_zero_of_mul hne)
    exact hmc b hb₁ v hv₁ z hz₁ (mul_ne_zero hb' hne')
  · intro hbig
    apply h3 i hi j hj k hk
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hbig

end ChenTriangle

end PartDispMainAggregate

section PartDispMainThree

open Filter Finset TwinSwitch TwinSwitch.RChenDisp Dyadic2k.RI
open scoped Classical

namespace ChenTriangle

/-- Two weights bounded by divisor powers are a single linked weight. -/
lemma norm_product_divisors {B v z : ℕ} (hv : v ≠ 0) (hz : z ≠ 0) {a b : ℂ}
    (ha : ‖a‖ ≤ (v.divisors.card:ℝ)^B) (hb : ‖b‖ ≤ (z.divisors.card:ℝ)^B) :
    ‖a*b‖ ≤ ((v*z).divisors.card:ℝ)^(2*B) := by
  have hp := mul_ne_zero hv hz
  have h₁ : (v.divisors.card:ℝ) ≤ (v*z).divisors.card :=
    Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd hp (dvd_mul_right v z)))
  have h₂ : (z.divisors.card:ℝ) ≤ (v*z).divisors.card :=
    Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd hp (dvd_mul_left z v)))
  rw [norm_mul,two_mul,pow_add]
  exact mul_le_mul (ha.trans (pow_le_pow_left₀ (by positivity) h₁ B))
    (hb.trans (pow_le_pow_left₀ (by positivity) h₂ B)) (norm_nonneg _) (by positivity)

/-- Three independent complex modulus weights, with cuts in their own ranges. -/
theorem aggregate_three_rect (A B P : ℕ) {margin u δ C₃ : ℝ}
    (hm₀ : 1/10^8 ≤ margin) (hm₁ : margin ≤ 1) (hu : 0 < u)
    (hδ : 0 < δ) (hP : 20 ≤ (P:ℝ)*margin/100) (hC₃ : 0 < C₃) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ {t q r s : ℝ} {N M V D₁ D₂ D₃ : ℕ} {J : Finset ℕ} {a b c : ℕ → ℂ},
      28/100 ≤ t → t ≤ 44/100 → TripleShape margin t q r s →
      (X:ℝ)^t/2 ≤ N → (N:ℝ) ≤ 2*(X:ℝ)^t →
      (X:ℝ)/3 ≤ (N:ℝ)*M → (N:ℝ)*M ≤ 2*(X:ℝ) →
      N ≤ V → V ≤ 2*N → J ⊆ Icc M (2*M) →
      (D₁:ℝ) ≤ 2*(X:ℝ)^q → (D₂:ℝ) ≤ 2*(X:ℝ)^r → (D₃:ℝ) ≤ 2*(X:ℝ)^s →
      (∀ n ∈ oddModuli D₁, ‖a n‖ ≤ (n.divisors.card:ℝ)^B) →
      (∀ v ∈ oddModuli D₂, ‖b v‖ ≤ (v.divisors.card:ℝ)^B) →
      (∀ z ∈ oddModuli D₃, ‖c z‖ ≤ (z.divisors.card:ℝ)^B) →
      (∀ v ∈ oddModuli D₂, ∀ z ∈ oddModuli D₃, b v*c z ≠ 0 →
        ∀ p : ℕ, p.Prime → p ∣ v*z → (X:ℝ)^u ≤ p) →
      (∀ v ∈ oddModuli D₂, ∀ z ∈ oddModuli D₃, b v*c z ≠ 0 →
        ∀ i ∈ (Ioc N V).filter Nat.Prime, Nat.Coprime i (v*z)) →
      (∀ p ∈ oddModuli D₁, ∀ v ∈ oddModuli D₂, ∀ z ∈ oddModuli D₃, a p*b v*c z ≠ 0 →
        ∀ m ∈ J, Nat.Coprime m (p*v*z)) →
      ThirdRange P X margin u δ C₃ M N D₁ D₂ D₃ ((Ioc N V).filter Nat.Prime)
        (fun v z => b v*c z) →
      ‖∑ p ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ z ∈ oddModuli D₃,
        a p*b v*c z*(discPrimeRect ((Ioc N V).filter Nat.Prime) J (p*v*z) : ℂ)‖ ≤
        C * X / (Real.log X)^A := by
  obtain ⟨C,hC,h₀⟩ := aggregate_rect A (2*B) P hm₀ hm₁ hu hδ hP hC₃
  refine ⟨C,hC,?_⟩
  filter_upwards [h₀] with X h
  intro t q r s N M V D₁ D₂ D₃ J a b c ht ht' hshape hn hn' hnm hnm' hv hv' hJ
    hq hr hs ha hb hc hwr hwc hmc h3
  have ha' : ∀ n ∈ oddModuli D₁, ‖a n‖ ≤ (n.divisors.card:ℝ)^(2*B) := by
    intro n hn₀
    have hpos := (mem_filter.mp hn₀).2.pos
    have hτ : (1:ℝ) ≤ n.divisors.card := by
      exact_mod_cast (show 1 ≤ n.divisors.card from card_pos.mpr
        ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hpos.ne'⟩⟩)
    exact (ha n hn₀).trans (pow_le_pow_right₀ hτ (by omega))
  have hw : ∀ v ∈ oddModuli D₂, ∀ z ∈ oddModuli D₃, ‖b v*c z‖ ≤
      ((v*z).divisors.card:ℝ)^(2*B) := fun v hv₀ z hz₀ =>
    norm_product_divisors (mem_filter.mp hv₀).2.pos.ne' (mem_filter.mp hz₀).2.pos.ne'
      (hb v hv₀) (hc z hz₀)
  simp only [mul_assoc (a _) (b _) (c _)] at hmc ⊢
  exact h (w:=fun v z => b v*c z) ht ht' hshape hn hn' hnm hnm' hv hv' hJ
    hq hr hs ha' hw hwr hwc hmc h3

/-- Arbitrary independent complex weights of norm at most one on the long variable. -/
theorem aggregate_rect_weighted (A B P : ℕ) {margin u δ C₃ : ℝ}
    (hm₀ : 1/10^8 ≤ margin) (hm₁ : margin ≤ 1) (hu : 0 < u)
    (hδ : 0 < δ) (hP : 20 ≤ (P:ℝ)*margin/100) (hC₃ : 0 < C₃) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ {t q r s : ℝ} {N M V D₁ D₂ D₃ : ℕ} {J : Finset ℕ} {γ a : ℕ → ℂ} {w : ℕ → ℕ → ℂ},
      28/100 ≤ t → t ≤ 44/100 → TripleShape margin t q r s →
      (X:ℝ)^t/2 ≤ N → (N:ℝ) ≤ 2*(X:ℝ)^t →
      (X:ℝ)/3 ≤ (N:ℝ)*M → (N:ℝ)*M ≤ 2*(X:ℝ) →
      N ≤ V → V ≤ 2*N → J ⊆ Icc M (2*M) →
      (D₁:ℝ) ≤ 2*(X:ℝ)^q → (D₂:ℝ) ≤ 2*(X:ℝ)^r → (D₃:ℝ) ≤ 2*(X:ℝ)^s →
      (∀ m ∈ J, ‖γ m‖ ≤ 1) →
      (∀ n ∈ oddModuli D₁, ‖a n‖ ≤ (n.divisors.card:ℝ)^B) →
      (∀ v ∈ oddModuli D₂, ∀ z ∈ oddModuli D₃, ‖w v z‖ ≤ ((v*z).divisors.card:ℝ)^B) →
      (∀ v ∈ oddModuli D₂, ∀ z ∈ oddModuli D₃, w v z ≠ 0 →
        ∀ p : ℕ, p.Prime → p ∣ v*z → (X:ℝ)^u ≤ p) →
      (∀ v ∈ oddModuli D₂, ∀ z ∈ oddModuli D₃, w v z ≠ 0 →
        ∀ i ∈ (Ioc N V).filter Nat.Prime, Nat.Coprime i (v*z)) →
      (∀ b ∈ oddModuli D₁, ∀ v ∈ oddModuli D₂, ∀ z ∈ oddModuli D₃, a b*w v z ≠ 0 →
        ∀ m ∈ J, Nat.Coprime m (b*v*z)) →
      ThirdRange P X margin u δ C₃ M N D₁ D₂ D₃ ((Ioc N V).filter Nat.Prime) w →
      ‖∑ b ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ z ∈ oddModuli D₃,
        a b*w v z*∑ m ∈ J, γ m*(discPrimeRect ((Ioc N V).filter Nat.Prime) {m} (b*v*z) : ℂ)‖ ≤
        C * X / (Real.log X)^A := by
  obtain ⟨C,hC,h₀⟩ := aggregate_rect A B P hm₀ hm₁ hu hδ hP hC₃
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [h₀] with X h
  intro t q r s N M V D₁ D₂ D₃ J γ a w ht ht' hshape hn hn' hnm hnm' hv hv' hJ
    hq hr hs hγ ha hw hwr hwc hmc h3
  rw [show 4*C*X/(Real.log X)^A = 4*(C*X/(Real.log X)^A) by ring]
  refine norm_three_weighted_of_subsets J (oddModuli D₁) (oddModuli D₂) (oddModuli D₃)
    γ a w (fun U d => (discPrimeRect ((Ioc N V).filter Nat.Prime) U d : ℂ)) hγ ?_ ?_ ?_
  · intro p hp v hv' z hz _
    exact ((mem_filter.mp hp).2.mul (mem_filter.mp hv').2).mul (mem_filter.mp hz).2
  · exact fun U _ _ ho => sum_discPrimeRect_singleton _ U ho
  · exact fun U hU => h ht ht' hshape hn hn' hnm hnm' hv hv' (hU.trans hJ)
      hq hr hs ha hw hwr hwc
      (fun p hp v hv₀ z hz₀ he m hm => hmc p hp v hv₀ z hz₀ he m (hU hm)) h3

end ChenTriangle

end PartDispMainThree
